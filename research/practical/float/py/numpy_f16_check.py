"""Cross-check of the integer fp32->fp16 reference (src/f16.c) and of the ggml portable replica
against numpy's float32->float16 cast, over all 2^32 inputs.  Usage:
    python3 -I py/numpy_f16_check.py <path to libf16.so built from src/f16.c>
"""
import ctypes, sys, warnings
import numpy as np

warnings.filterwarnings("ignore")
lib = ctypes.CDLL(sys.argv[1])
CH = 1 << 24
buf_ref = np.empty(CH, dtype=np.uint16)
buf_port = np.empty(CH, dtype=np.uint16)
bad_ref = bad_port = nan_payload_diff = 0
first = None
for start in range(0, 1 << 32, CH):
    u = np.arange(start, start + CH, dtype=np.uint64).astype(np.uint32)
    x = u.view(np.float32)
    h = x.astype(np.float16).view(np.uint16)
    lib.ref_f32_to_f16_chunk(ctypes.c_uint32(start), ctypes.c_uint32(CH), buf_ref.ctypes.data_as(ctypes.c_void_p))
    lib.port_f32_to_f16_chunk(ctypes.c_uint32(start), ctypes.c_uint32(CH), buf_port.ctypes.data_as(ctypes.c_void_p))
    isnan = (u & 0x7FFFFFFF) > 0x7F800000
    d = (h != buf_ref) & ~isnan
    bad_ref += int(d.sum())
    if first is None and d.any():
        first = int(u[np.argmax(d)])
    bad_port += int(((h != buf_port) & ~isnan).sum())
    nan_payload_diff += int(((h != buf_ref) & isnan).sum())
print(f"numpy {np.__version__}: non-NaN mismatches vs integer reference: {bad_ref}"
      + (f" (first 0x{first:08x})" if first is not None else ""))
print(f"numpy: non-NaN mismatches vs ggml portable replica: {bad_port}")
print(f"numpy: NaN inputs whose fp16 bits differ from the payload-keeping x86 policy: {nan_payload_diff}")
