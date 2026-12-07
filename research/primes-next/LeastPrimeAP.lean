/-
Stand-alone, Mathlib-only elementary lemma used by
`research/primes-next/least-prime-ap.md` and `primes-next-note/main.tex`.

The counting-then-bisection finder (Proposition `prop:alg`, the `FIND` primitive) is correct because the
"count below a threshold" function `count P x = #{n ≤ x : P n}` is monotone and becomes positive *exactly*
at the least `n` with `P n`.  Specialised to `P n := n.Prime ∧ n % q = a`, this says: the least prime in the
arithmetic progression `a (mod q)` is the least `x` at which the progression count `π(x;q,a)` is positive --
which is what the bisection searches for.

No `sorry`, no extra `axiom`.  `#print axioms` below reports only `propext`, `Classical.choice`, `Quot.sound`.
-/
import Mathlib

open Finset

namespace PrimesNext

/-- The exact count of solutions `n ≤ x` of a decidable predicate `P`. -/
def count (P : ℕ → Prop) [DecidablePred P] (x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter P).card

/-- The count below a threshold is monotone in the threshold (so bisection on it is well defined). -/
theorem count_mono {P : ℕ → Prop} [DecidablePred P] : Monotone (count P) := by
  intro a b hab
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  intro n hn
  rw [Finset.mem_range] at hn ⊢
  omega

/-- **Finder correctness.**  The count `#{n ≤ x : P n}` is positive iff the least `n` with `P n` is `≤ x`.
Hence the least `x` making the count positive is exactly `Nat.find h`, the least solution. -/
theorem count_pos_iff_find_le {P : ℕ → Prop} [DecidablePred P] (h : ∃ n, P n) (x : ℕ) :
    0 < count P x ↔ Nat.find h ≤ x := by
  unfold count
  rw [Finset.card_pos, Finset.filter_nonempty_iff, Nat.find_le_iff]
  constructor
  · rintro ⟨m, hm, hPm⟩
    exact ⟨m, Nat.lt_succ_iff.1 (Finset.mem_range.1 hm), hPm⟩
  · rintro ⟨m, hm, hPm⟩
    exact ⟨m, Finset.mem_range.2 (Nat.lt_succ_iff.2 hm), hPm⟩

/-- Specialisation to the arithmetic-progression prime pattern `P n := n.Prime ∧ n % q = a`:
the progression count `π(x;q,a) = count P x` is positive iff the least prime `≡ a (mod q)` is `≤ x`.
This is the equivalence the bisection in the paper relies on. -/
theorem progression_count_pos_iff_least_prime_le
    (q a x : ℕ) (h : ∃ n, Nat.Prime n ∧ n % q = a) :
    0 < count (fun n => Nat.Prime n ∧ n % q = a) x ↔ Nat.find h ≤ x :=
  count_pos_iff_find_le h x

end PrimesNext

#print axioms PrimesNext.count_mono
#print axioms PrimesNext.count_pos_iff_find_le
#print axioms PrimesNext.progression_count_pos_iff_least_prime_le
