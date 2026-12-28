import Mathlib

/-!
# A larger constant for graphs without triangles and four-cycles
Statements only.
-/

open Filter SimpleGraph

namespace Erdos573

open scoped Classical in
/-- `ex(n; {C_k : k in L})`: the greatest number of edges of a simple graph on `n` vertices that
contains no cycle `C_k` with `k` in `L` as a (not necessarily induced) subgraph. This is the
definition used in `miraleung/formal-conjectures-proofs` (`erdos-573`, Apache License 2.0). -/
noncomputable def cycleExtremalNumber (L : Set ℕ) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun G : SimpleGraph (Fin n) => ∀ k ∈ L, (cycleGraph k).Free G).sup
    fun G => G.edgeFinset.card

/-- The family: for `w = 4 ^ i` there are `w (10144 w ^ 2 + 672 w + 8) / 3` edges on
`16 w (28 w + 1)` vertices. -/
theorem family_lower_bound (i : ℕ) :
    4 ^ i * (10144 * (4 ^ i) ^ 2 + 672 * 4 ^ i + 8) ≤
      3 * cycleExtremalNumber {3, 4} (16 * 4 ^ i * (28 * 4 ^ i + 1)) := by
  sorry

/-- For infinitely many `n`, `ex(n; {C_3, C_4})` is at least `317 / (84 √14)` times
`(n / 2) ^ (3 / 2)`. The constant is `1.00859...`. -/
theorem frequently_lower_bound :
    ∃ᶠ n : ℕ in atTop, 317 / (84 * Real.sqrt 14) * ((n : ℝ) / 2) ^ (3 / 2 : ℝ) ≤
      (cycleExtremalNumber {3, 4} n : ℝ) := by
  sorry

/-- The upper limit of `ex(n; {C_3, C_4}) / (n / 2) ^ (3 / 2)`, taken in the extended real
numbers, is at least `317 / (84 √14)`. -/
theorem limsup_lower_bound :
    ((317 / (84 * Real.sqrt 14) : ℝ) : EReal) ≤
      limsup (fun n : ℕ =>
        (((cycleExtremalNumber {3, 4} n : ℝ) / ((n : ℝ) / 2) ^ (3 / 2 : ℝ) : ℝ) : EReal)) atTop := by
  sorry

/-- The constant is larger than `1.0085`. -/
theorem constant_gt : (1.0085 : ℝ) < 317 / (84 * Real.sqrt 14) := by
  sorry

end Erdos573
