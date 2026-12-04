/-
Ramanujan's evaluation `μ(d) = ∑_{0 ≤ x < d, (x,d)=1} e(x/d)` and the resulting four-factor form
of the prime indicator and of its two-point correlations (pure mathematics; see
`research/primes-constellations/notes.md`, §3).

* `ramanujan_sum`      : `∑_{x ∈ unitsOf d} e(x/d) = μ(d)` for `d ≥ 1`   (Lemma 3.2 of Hexagon 2612.00123).
* `ind_eq_phase_sum`   : for `n ≥ 1`,
    `1_prime(n) = -∑_{x ∈ U(n)} ∑_{d ∣ n} ∑_{y ∈ U(d)} (log (n/d) / log n) e(x/n) e(y/d)`.
* `twin_phase_sum`     : `#{2 ≤ n ≤ N : n, n+h prime}` as the sum, over the two independent index
                         triples `(x₁,d₁,y₁)` at `n` and `(x₂,d₂,y₂)` at `n+h`, of the product of the
                         two four-factor amplitudes (eight analytic factors).
* `indicator_approx`   : amplitudes within `ε` give an indicator within `n² ε` (per-`n` Prop. 3.6).
No `sorry`, no `axiom`, no `native_decide`.
-/
import PortsLean.PrimeCorrelation

set_option linter.deprecated false

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt Real

namespace PrimeCorrelation

/-- `Units(d) = {0 ≤ x < d : gcd(x,d) = 1}`; note `unitsOf 1 = {0}`. -/
def unitsOf (d : ℕ) : Finset ℕ := (range d).filter fun x => x.Coprime d

/-- The phase `e(x/d) = exp(2πi x/d)`. -/
noncomputable def ePhase (x d : ℕ) : ℂ := Complex.exp (2 * π * Complex.I * ((x : ℂ) / (d : ℂ)))

theorem ePhase_eq_pow (x d : ℕ) :
    ePhase x d = Complex.exp (2 * π * Complex.I / d) ^ x := by
  rw [ePhase, ← Complex.exp_nat_mul]
  congr 1
  ring

theorem sum_units_eq_sum_primitiveRoots (d : ℕ) (hd : d ≠ 0) :
    ∑ x ∈ unitsOf d, ePhase x d = ∑ ζ ∈ primitiveRoots d ℂ, ζ := by
  have himg : primitiveRoots d ℂ = (unitsOf d).image fun x => ePhase x d := by
    ext ζ
    rw [mem_primitiveRoots (Nat.pos_of_ne_zero hd), Complex.isPrimitiveRoot_iff ζ d hd]
    simp only [unitsOf, mem_image, mem_filter, mem_range, ePhase]
    constructor
    · rintro ⟨i, hi, hc, rfl⟩; exact ⟨i, ⟨hi, hc⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hc⟩, rfl⟩; exact ⟨i, hi, hc, rfl⟩
  rw [himg, Finset.sum_image]
  intro x hx y hy hxy
  have hx' : x < d := by simpa [unitsOf] using (Finset.mem_filter.mp hx).1
  have hy' : y < d := by simpa [unitsOf] using (Finset.mem_filter.mp hy).1
  simp only [ePhase_eq_pow] at hxy
  exact (Complex.isPrimitiveRoot_exp d hd).pow_inj hx' hy' hxy

theorem sum_nthRoots (n : ℕ) (hn : 0 < n) :
    ∑ ζ ∈ Polynomial.nthRootsFinset n (1 : ℂ), ζ = if n = 1 then 1 else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
  have : NeZero n := ⟨hn.ne'⟩
  set ζ₀ := Complex.exp (2 * π * Complex.I / n) with hζ₀
  have himg : Polynomial.nthRootsFinset n (1 : ℂ) = (range n).image fun i => ζ₀ ^ i := by
    ext ξ
    rw [Polynomial.mem_nthRootsFinset hn, mem_image]
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one h
      exact ⟨i, mem_range.mpr hi, rfl⟩
    · rintro ⟨i, -, rfl⟩
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  rw [himg, Finset.sum_image]
  · by_cases h1 : n = 1
    · subst h1; simp
    · rw [if_neg h1]
      exact hζ.geom_sum_eq_zero (by omega)
  · intro i hi j hj hij
    exact hζ.pow_inj (mem_range.mp hi) (mem_range.mp hj) hij

/-- **Ramanujan's evaluation of the Möbius function.** -/
theorem ramanujan_sum (d : ℕ) (hd : 0 < d) :
    ∑ x ∈ unitsOf d, ePhase x d = ((μ d : ℤ) : ℂ) := by
  rw [sum_units_eq_sum_primitiveRoots d hd.ne']
  have key : ∀ n > 0, ∑ a ∈ n.divisors, (fun a => ∑ ζ ∈ primitiveRoots a ℂ, ζ) a =
      (fun n : ℕ => if n = 1 then (1 : ℂ) else 0) n := by
    intro n hn
    classical
    show ∑ a ∈ n.divisors, ∑ ζ ∈ primitiveRoots a ℂ, ζ = if n = 1 then (1 : ℂ) else 0
    rw [← sum_nthRoots n hn, IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots,
      Finset.sum_biUnion]
    intro a _ b _ hab
    exact IsPrimitiveRoot.disjoint hab
  have inv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℂ)).1 key d hd
  rw [← inv]
  rw [Finset.sum_eq_single (d, 1)]
  · simp
  · rintro ⟨a, b⟩ hab hne
    have hb : b ≠ 1 := by
      rintro rfl
      apply hne
      have := (Nat.mem_divisorsAntidiagonal.mp hab).1
      simp at this
      simp [this]
    simp [hb]
  · intro h
    exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨by simp, hd.ne'⟩) h

/-- The four-factor amplitude `A(n,d,x,y) = (log (n/d) / log n) e(x/n) e(y/d)`. -/
noncomputable def amplitude (n d x y : ℕ) : ℂ :=
  ((Real.log ((n / d : ℕ) : ℝ) / Real.log n : ℝ) : ℂ) * ePhase x n * ePhase y d

/-- The prime indicator as a triple sum of four-factor amplitudes (no factorisation of `n`). -/
theorem ind_eq_phase_sum (n : ℕ) (hn : 0 < n) :
    ((ind n : ℝ) : ℂ) =
      -∑ x ∈ unitsOf n, ∑ d ∈ n.divisors, ∑ y ∈ unitsOf d, amplitude n d x y := by
  have h1 := ind_eq_divisor_sum n
  have hsum : ∑ x ∈ unitsOf n, ∑ d ∈ n.divisors, ∑ y ∈ unitsOf d, amplitude n d x y =
      ∑ d ∈ n.divisors, ((Real.log ((n / d : ℕ) : ℝ) / Real.log n : ℝ) : ℂ) *
        (((μ n : ℤ) : ℂ) * ((μ d : ℤ) : ℂ)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    rw [← ramanujan_sum n hn, ← ramanujan_sum d hdpos, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [amplitude]
    ring
  rw [hsum, h1]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

/-- The two-point correlation as a sum over two independent index triples: eight analytic factors
per summand.  With `h = 2` this is the twin-prime count. -/
theorem twin_phase_sum (N h : ℕ) :
    ((((Icc 1 N).filter fun n => n.Prime ∧ (n + h).Prime).card : ℝ) : ℂ) =
      ∑ n ∈ Icc 1 N,
        (∑ x₁ ∈ unitsOf n, ∑ d₁ ∈ n.divisors, ∑ y₁ ∈ unitsOf d₁,
          ∑ x₂ ∈ unitsOf (n + h), ∑ d₂ ∈ (n + h).divisors, ∑ y₂ ∈ unitsOf d₂,
            amplitude n d₁ x₁ y₁ * amplitude (n + h) d₂ x₂ y₂) := by
  have hcard := constellation_card (Icc 1 N) (k := 2) (fun n i => if i = 0 then n else n + h)
  simp only [Fin.forall_fin_two, Fin.prod_univ_two, amp_eq_ind] at hcard
  have hcard' : ((((Icc 1 N).filter fun n => n.Prime ∧ (n + h).Prime).card : ℝ) : ℂ) =
      ∑ n ∈ Icc 1 N, ((ind n : ℝ) : ℂ) * ((ind (n + h) : ℝ) : ℂ) := by
    have := congrArg (fun r : ℝ => (r : ℂ)) hcard
    simpa using this
  rw [hcard']
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 0 < n := (Finset.mem_Icc.mp hn).1
  rw [ind_eq_phase_sum n hn1, ind_eq_phase_sum (n + h) (by omega), neg_mul_neg, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun d₁ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d₂ _ => ?_
  rw [Finset.mul_sum]

theorem card_unitsOf (d : ℕ) : (unitsOf d).card = d.totient := by
  rw [Nat.totient_eq_card_coprime, unitsOf]
  congr 1
  ext x
  simp [Nat.coprime_comm]

/-- **One indicator from approximate amplitudes** (the per-`n` form of Proposition 3.6 of Hexagon
2612.00123): if `B` is within `ε` of the amplitude at every index triple of `n`, then the
approximate indicator `-∑∑∑ B` is within `n² ε` of `1_prime(n)`. -/
theorem indicator_approx (n : ℕ) (hn : 0 < n) (B : ℕ → ℕ → ℕ → ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (hB : ∀ x ∈ unitsOf n, ∀ d ∈ n.divisors, ∀ y ∈ unitsOf d,
      ‖B d x y - amplitude n d x y‖ ≤ ε) :
    ‖(-∑ x ∈ unitsOf n, ∑ d ∈ n.divisors, ∑ y ∈ unitsOf d, B d x y) - ((ind n : ℝ) : ℂ)‖ ≤
      (n : ℝ) ^ 2 * ε := by
  rw [ind_eq_phase_sum n hn, neg_sub_neg, ← Finset.sum_sub_distrib]
  have h1 : ∀ x ∈ unitsOf n,
      ‖∑ d ∈ n.divisors, ∑ y ∈ unitsOf d, amplitude n d x y -
        ∑ d ∈ n.divisors, ∑ y ∈ unitsOf d, B d x y‖ ≤ (n : ℝ) * ε := by
    intro x hx
    rw [← Finset.sum_sub_distrib]
    have h2 : ∀ d ∈ n.divisors,
        ‖∑ y ∈ unitsOf d, amplitude n d x y - ∑ y ∈ unitsOf d, B d x y‖ ≤ (d.totient : ℝ) * ε := by
      intro d hd
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ y ∈ unitsOf d, ‖amplitude n d x y - B d x y‖ ≤ ∑ _y ∈ unitsOf d, ε :=
            Finset.sum_le_sum fun y hy => by rw [norm_sub_rev]; exact hB x hx d hd y hy
        _ = (d.totient : ℝ) * ε := by rw [Finset.sum_const, card_unitsOf, nsmul_eq_mul]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ d ∈ n.divisors, ‖∑ y ∈ unitsOf d, amplitude n d x y - ∑ y ∈ unitsOf d, B d x y‖
        ≤ ∑ d ∈ n.divisors, (d.totient : ℝ) * ε := Finset.sum_le_sum h2
      _ = (n : ℝ) * ε := by
          rw [← Finset.sum_mul]
          congr 1
          exact_mod_cast Nat.sum_totient n
  refine (norm_sum_le _ _).trans ?_
  calc ∑ x ∈ unitsOf n, ‖∑ d ∈ n.divisors, ∑ y ∈ unitsOf d, amplitude n d x y -
          ∑ d ∈ n.divisors, ∑ y ∈ unitsOf d, B d x y‖
      ≤ ∑ _x ∈ unitsOf n, (n : ℝ) * ε := Finset.sum_le_sum h1
    _ = (n.totient : ℝ) * ((n : ℝ) * ε) := by rw [Finset.sum_const, card_unitsOf, nsmul_eq_mul]
    _ ≤ (n : ℝ) * ((n : ℝ) * ε) := by
        have : (n.totient : ℝ) ≤ n := by exact_mod_cast Nat.totient_le n
        have h0 : 0 ≤ (n : ℝ) * ε := mul_nonneg (Nat.cast_nonneg n) hε
        exact mul_le_mul_of_nonneg_right this h0
    _ = (n : ℝ) ^ 2 * ε := by ring

end PrimeCorrelation
