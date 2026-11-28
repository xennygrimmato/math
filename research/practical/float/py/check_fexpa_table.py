"""Checks that the FEXPA coefficient table used in src/vexp.h (nearest 23-bit fraction of 2^(i/64))
equals the table of the Arm pseudocode as reproduced in QEMU's target/arm/tcg/sve_helper.c.
The QEMU file is read as text only.  Usage: python3 -I py/check_fexpa_table.py <path to sve_helper.c>
"""
import re, sys
if len(sys.argv) < 2 or not sys.argv[1]:
    print("no sve_helper.c given; fetch https://raw.githubusercontent.com/qemu/qemu/master/target/arm/tcg/sve_helper.c")
    sys.exit(0)
t = open(sys.argv[1]).read()
seg = t[t.index("HELPER(sve_fexpa_s)"):][:1500]
vals = [int(v, 16) for v in re.findall(r"0x([0-9a-f]{6})", seg)][:64]
mine = [round((2 ** (k / 64) - 1) * 2 ** 23) for k in range(64)]
print(f"{len(vals)} entries read; {sum(a != b for a, b in zip(vals, mine))} differ from round((2^(i/64)-1)*2^23)")
