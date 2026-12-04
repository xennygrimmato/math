/-
Pure-mathematics core of `research/primes-constellations/notes.md`.

What is here (no `sorry`, no `axiom`, no `native_decide`):

* `amp_eq_ind`        : for every `n : ℕ`, `-μ(n) Λ(n) / log n = 1_prime(n)` (with `x / 0 = 0`);
                        this is Lemma 3.1 of Hexagon 2612.00123, for all `n` including `0, 1`.
* `ind_eq_divisor_sum`: `1_prime(n) = -(log n)⁻¹ ∑_{d ∣ n} μ(n) μ(d) log (n / d)`  (uses `Λ = μ * log`).
* `constellation_card`: `#{v ∈ V : arg v i prime for all i} = ∑_{v ∈ V} ∏_i amp (arg v i)`.
* `twin_card`, `goldbach_card`, `poly_card`: the three instances used in the notes.
* `prod_sub_prod_le`  : product stability, `‖∏ b - ∏ a‖ ≤ (1 + η)^k - 1` when `‖a i‖ ≤ 1`, `‖b i - a i‖ ≤ η`.
* `floor_re_add_half` : a complex number within `< 1/2` of an integer rounds to it.
* `constellation_round`: exact rounding for an arbitrary finite index set and `k` prime conditions,
                        from a uniform bound `η` on the error of the approximate indicator.
* `twin_round`, `goldbach_round`: the instances.
* `sum_approx`        : `‖∑_T B - ∑_T A‖ ≤ #T · ε` (the passage from amplitudes to one indicator).

What is NOT here: Ramanujan's evaluation `μ(d) = ∑_{(x,d)=1} e(x/d)`, the Cauchy quadrature, the
fixed-point tables, the counting network, the machines.  Those are in the Lean development of
Hexagon 2612.00123 (not built here).
-/
import Mathlib

set_option linter.deprecated false

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

namespace PrimeCorrelation

/-- The real prime indicator. -/
noncomputable def ind (n : ℕ) : ℝ := if n.Prime then 1 else 0

/-- The amplitude `-μ(n) Λ(n) / log n`. -/
noncomputable def amp (n : ℕ) : ℝ := -((μ n : ℤ) : ℝ) * Λ n / Real.log n

/-- `1_prime(n) = -μ(n) Λ(n) / log n` for every natural number `n`
(for `n = 0, 1` both sides are `0`). -/
theorem amp_eq_ind (n : ℕ) : amp n = ind n := by
  unfold amp ind
  by_cases hp : n.Prime
  · have hlog : Real.log (n : ℝ) ≠ 0 := by
      have : (1 : ℝ) < n := by exact_mod_cast hp.one_lt
      exact (Real.log_pos this).ne'
    rw [if_pos hp, ArithmeticFunction.moebius_apply_prime hp,
      ArithmeticFunction.vonMangoldt_apply_prime hp]
    field_simp
    push_cast
    ring
  · rw [if_neg hp]
    by_cases hpp : IsPrimePow n
    · rw [ArithmeticFunction.moebius_apply_isPrimePow_not_prime hpp hp]
      simp
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hpp]
      simp

theorem ind_zero_or_one (n : ℕ) : ind n = 0 ∨ ind n = 1 := by
  unfold ind; split_ifs <;> simp

theorem norm_ind_le_one (n : ℕ) : ‖((ind n : ℝ) : ℂ)‖ ≤ 1 := by
  rcases ind_zero_or_one n with h | h <;> simp [h]

/-- `Λ(n) = ∑_{d ∣ n} μ(d) log (n / d)`, the form used in the four-factor formula. -/
theorem vonMangoldt_eq_sum (n : ℕ) :
    Λ n = ∑ d ∈ n.divisors, ((μ d : ℤ) : ℝ) * Real.log ((n / d : ℕ) : ℝ) := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n)
    ArithmeticFunction.moebius_mul_log_eq_vonMangoldt
  simp only [ArithmeticFunction.mul_apply] at h
  rw [← h, Nat.sum_divisorsAntidiagonal (fun d m => ((μ : ArithmeticFunction ℝ) d) *
    ArithmeticFunction.log m)]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [ArithmeticFunction.log_apply]

/-- The indicator as a divisor sum of products of two Möbius values and a ratio of logarithms. -/
theorem ind_eq_divisor_sum (n : ℕ) :
    ind n = -(Real.log n)⁻¹ *
      ∑ d ∈ n.divisors, ((μ n : ℤ) : ℝ) * ((μ d : ℤ) : ℝ) * Real.log ((n / d : ℕ) : ℝ) := by
  rw [← amp_eq_ind, amp, vonMangoldt_eq_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

section counts

variable {α : Type*}

/-- A product of prime indicators is the indicator of the conjunction. -/
theorem prod_ind {k : ℕ} (a : Fin k → ℕ) :
    ∏ i, ind (a i) = if ∀ i, (a i).Prime then 1 else 0 := by
  by_cases h : ∀ i, (a i).Prime
  · rw [if_pos h]
    exact Finset.prod_eq_one fun i _ => by simp [ind, h i]
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ind, hi])

/-- Constellation counts as sums of products of amplitudes: for a finite index set `V` and `k`
"forms" `arg v i`, the number of `v ∈ V` with all `arg v i` prime is `∑_v ∏_i amp (arg v i)`. -/
theorem constellation_card [DecidableEq α] (V : Finset α) {k : ℕ} (arg : α → Fin k → ℕ) :
    ((V.filter fun v => ∀ i, (arg v i).Prime).card : ℝ) = ∑ v ∈ V, ∏ i, amp (arg v i) := by
  simp_rw [amp_eq_ind, prod_ind]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Twin primes (shift `h`): `#{n ≤ N : n, n + h prime} = ∑_{n ≤ N} amp n * amp (n + h)`. -/
theorem twin_card (N h : ℕ) :
    (((range (N + 1)).filter fun n => n.Prime ∧ (n + h).Prime).card : ℝ) =
      ∑ n ∈ range (N + 1), amp n * amp (n + h) := by
  have := constellation_card (range (N + 1)) (k := 2) (fun n i => if i = 0 then n else n + h)
  simp only [Fin.forall_fin_two, Fin.prod_univ_two] at this
  simpa using this

/-- Goldbach: the number of ordered pairs of primes `(p, q)` with `p + q = N`. -/
theorem goldbach_card (N : ℕ) :
    (((antidiagonal N).filter fun pq : ℕ × ℕ => pq.1.Prime ∧ pq.2.Prime).card : ℝ) =
      ∑ pq ∈ antidiagonal N, amp pq.1 * amp pq.2 := by
  have := constellation_card (antidiagonal N) (k := 2)
    (fun pq i => if i = 0 then pq.1 else pq.2)
  simp only [Fin.forall_fin_two, Fin.prod_univ_two] at this
  simpa using this

/-- Prime values of an arbitrary function `f : ℕ → ℕ` (e.g. `n ↦ n^2 + 1`). -/
theorem poly_card (f : ℕ → ℕ) (X : ℕ) :
    (((range (X + 1)).filter fun n => (f n).Prime).card : ℝ) = ∑ n ∈ range (X + 1), amp (f n) := by
  have := constellation_card (range (X + 1)) (k := 1) (fun n _ => f n)
  simp only [Fin.forall_fin_one, Fin.prod_univ_one] at this
  simpa using this

end counts

section stability

/-- Product stability: if every `a i` has norm at most `1` and `b i` is within `η` of `a i`, then
the products differ by at most `(1 + η)^k - 1`, where `k` is the number of factors. -/
theorem prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℂ) (η : ℝ)
    (hη : 0 ≤ η) (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i - a i‖ ≤ η) :
    ‖∏ i ∈ s, b i - ∏ i ∈ s, a i‖ ≤ (1 + η) ^ s.card - 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have ha' : ∀ i ∈ s, ‖a i‖ ≤ 1 := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hb' : ∀ i ∈ s, ‖b i - a i‖ ≤ η := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have ih' := ih ha' hb'
    have hbj : ‖b j‖ ≤ 1 + η := by
      have h1 : ‖b j‖ ≤ ‖a j‖ + ‖b j - a j‖ := by
        have := norm_add_le (a j) (b j - a j)
        simpa using this
      have h2 := ha j (Finset.mem_insert_self j s)
      have h3 := hb j (Finset.mem_insert_self j s)
      linarith
    have hpa : ‖∏ i ∈ s, a i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) ha'
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hsplit : b j * ∏ i ∈ s, b i - a j * ∏ i ∈ s, a i =
        b j * (∏ i ∈ s, b i - ∏ i ∈ s, a i) + (b j - a j) * ∏ i ∈ s, a i := by ring
    rw [hsplit]
    have hpow : (0 : ℝ) ≤ (1 + η) ^ s.card - 1 := by
      have : (1 : ℝ) ≤ (1 + η) ^ s.card := one_le_pow₀ (by linarith)
      linarith
    calc ‖b j * (∏ i ∈ s, b i - ∏ i ∈ s, a i) + (b j - a j) * ∏ i ∈ s, a i‖
        ≤ ‖b j‖ * ‖∏ i ∈ s, b i - ∏ i ∈ s, a i‖ + ‖b j - a j‖ * ‖∏ i ∈ s, a i‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ (1 + η) * ((1 + η) ^ s.card - 1) + η * 1 := by
          have h3 := hb j (Finset.mem_insert_self j s)
          gcongr
      _ = (1 + η) ^ (s.card + 1) - 1 := by ring

/-- Sum stability over a finite index set: the passage from amplitudes to one indicator. -/
theorem sum_approx {τ : Type*} (T : Finset τ) (A B : τ → ℂ) (ε : ℝ)
    (h : ∀ x ∈ T, ‖B x - A x‖ ≤ ε) : ‖∑ x ∈ T, B x - ∑ x ∈ T, A x‖ ≤ T.card * ε := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ x ∈ T, ‖B x - A x‖ ≤ ∑ _x ∈ T, ε := Finset.sum_le_sum h
    _ = T.card * ε := by rw [Finset.sum_const, nsmul_eq_mul]

/-- A complex number at distance less than `1/2` from an integer rounds to that integer. -/
theorem floor_re_add_half (z : ℂ) (m : ℤ) (h : ‖z - (m : ℂ)‖ < 1 / 2) :
    ⌊z.re + 1 / 2⌋ = m := by
  have hre : |z.re - m| < 1 / 2 := by
    have h1 : |(z - (m : ℂ)).re| ≤ ‖z - (m : ℂ)‖ := Complex.abs_re_le_norm _
    have h2 : (z - (m : ℂ)).re = z.re - m := by simp
    rw [h2] at h1
    linarith
  rw [abs_lt] at hre
  rw [Int.floor_eq_iff]
  constructor <;> linarith [hre.1, hre.2]

/-- **Exact rounding for prime constellation counts.**  Let `V` be a finite index set, `arg v i`
(`i < k`) natural numbers attached to `v ∈ V`, and `Pt` any complex-valued "approximate prime
indicator" with `‖Pt n - 1_prime(n)‖ ≤ η` at all arguments that occur.  If
`#V · ((1 + η)^k - 1) < 1/2`, then rounding the real part of `∑_{v ∈ V} ∏_i Pt (arg v i)` gives
exactly the number of `v ∈ V` for which all `arg v i` are prime. -/
theorem constellation_round {α : Type*} [DecidableEq α] (V : Finset α) {k : ℕ}
    (arg : α → Fin k → ℕ) (Pt : ℕ → ℂ) (η : ℝ) (hη : 0 ≤ η)
    (happ : ∀ v ∈ V, ∀ i, ‖Pt (arg v i) - ((ind (arg v i) : ℝ) : ℂ)‖ ≤ η)
    (hbud : (V.card : ℝ) * ((1 + η) ^ k - 1) < 1 / 2) :
    ⌊(∑ v ∈ V, ∏ i, Pt (arg v i)).re + 1 / 2⌋ =
      ((V.filter fun v => ∀ i, (arg v i).Prime).card : ℤ) := by
  apply floor_re_add_half
  have hcount : (((V.filter fun v => ∀ i, (arg v i).Prime).card : ℤ) : ℂ) =
      ∑ v ∈ V, ∏ i, ((ind (arg v i) : ℝ) : ℂ) := by
    have h := constellation_card V arg
    simp_rw [amp_eq_ind] at h
    have h' := congrArg (fun x : ℝ => (x : ℂ)) h
    simp only [Complex.ofReal_sum, Complex.ofReal_prod] at h'
    rw [← h']
    simp
  rw [hcount]
  refine lt_of_le_of_lt ?_ hbud
  have hterm : ∀ v ∈ V, ‖∏ i, Pt (arg v i) - ∏ i, ((ind (arg v i) : ℝ) : ℂ)‖ ≤
      (1 + η) ^ k - 1 := by
    intro v hv
    have := prod_sub_prod_le (Finset.univ : Finset (Fin k))
      (fun i => ((ind (arg v i) : ℝ) : ℂ)) (fun i => Pt (arg v i)) η hη
      (fun i _ => norm_ind_le_one _) (fun i _ => happ v hv i)
    simpa using this
  exact sum_approx V _ _ _ hterm

/-- Twin primes with shift `h`: rounding the approximate correlation sum is exact as soon as
`(N + 1) · ((1 + η)^2 - 1) < 1/2`. -/
theorem twin_round (N h : ℕ) (Pt : ℕ → ℂ) (η : ℝ) (hη : 0 ≤ η)
    (happ : ∀ n ≤ N + h, ‖Pt n - ((ind n : ℝ) : ℂ)‖ ≤ η)
    (hbud : ((N : ℝ) + 1) * ((1 + η) ^ 2 - 1) < 1 / 2) :
    ⌊(∑ n ∈ range (N + 1), Pt n * Pt (n + h)).re + 1 / 2⌋ =
      (((range (N + 1)).filter fun n => n.Prime ∧ (n + h).Prime).card : ℤ) := by
  have := constellation_round (range (N + 1)) (k := 2) (fun n i => if i = 0 then n else n + h)
    Pt η hη ?_ (by simpa using hbud)
  · simp only [Fin.forall_fin_two, Fin.prod_univ_two] at this
    simpa using this
  · intro n hn i
    have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    fin_cases i
    · exact happ n (by omega)
    · exact happ (n + h) (by omega)

/-- Goldbach: rounding the approximate convolution gives the number of ordered pairs of primes
`(p, q)` with `p + q = N`, as soon as `(N + 1) · ((1 + η)^2 - 1) < 1/2`. -/
theorem goldbach_round (N : ℕ) (Pt : ℕ → ℂ) (η : ℝ) (hη : 0 ≤ η)
    (happ : ∀ n ≤ N, ‖Pt n - ((ind n : ℝ) : ℂ)‖ ≤ η)
    (hbud : ((N : ℝ) + 1) * ((1 + η) ^ 2 - 1) < 1 / 2) :
    ⌊(∑ pq ∈ antidiagonal N, Pt pq.1 * Pt pq.2).re + 1 / 2⌋ =
      (((antidiagonal N).filter fun pq : ℕ × ℕ => pq.1.Prime ∧ pq.2.Prime).card : ℤ) := by
  have := constellation_round (antidiagonal N) (k := 2)
    (fun pq i => if i = 0 then pq.1 else pq.2) Pt η hη ?_
    (by simpa [Finset.Nat.card_antidiagonal] using hbud)
  · simp only [Fin.forall_fin_two, Fin.prod_univ_two] at this
    simpa using this
  · intro pq hpq i
    have hsum : pq.1 + pq.2 = N := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
    fin_cases i
    · exact happ pq.1 (by omega)
    · exact happ pq.2 (by omega)

end stability

end PrimeCorrelation
