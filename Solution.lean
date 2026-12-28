import Mathlib
import Erdos573Pencil

/-!
# A larger constant for graphs without triangles and four-cycles
Statements and proofs.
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
  classical
  obtain ⟨G, h3, h4, hE⟩ := Erdos573Pencil.exists_graph i
  have hmem : G ∈ Finset.univ.filter (fun G' : SimpleGraph (Fin (16 * 4 ^ i * (28 * 4 ^ i + 1))) =>
      ∀ k ∈ ({3, 4} : Set ℕ), (cycleGraph k).Free G') := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ G, fun k hk => ?_⟩
    rcases hk with rfl | rfl
    · exact h3
    · exact h4
  have hle := Finset.le_sup
    (f := fun G' : SimpleGraph (Fin (16 * 4 ^ i * (28 * 4 ^ i + 1))) => G'.edgeFinset.card) hmem
  rw [← hE]
  refine Nat.mul_le_mul_left 3 ?_
  unfold cycleExtremalNumber
  convert hle

/-- For infinitely many `n`, `ex(n; {C_3, C_4})` is at least `317 / (84 √14)` times
`(n / 2) ^ (3 / 2)`. The constant is `1.00859...`. -/
theorem frequently_lower_bound :
    ∃ᶠ n : ℕ in atTop, 317 / (84 * Real.sqrt 14) * ((n : ℝ) / 2) ^ (3 / 2 : ℝ) ≤
      (cycleExtremalNumber {3, 4} n : ℝ) := by
  rw [frequently_atTop]
  intro N
  refine ⟨16 * 4 ^ N * (28 * 4 ^ N + 1), ?_, ?_⟩
  · have h1 : N < 4 ^ N := Nat.lt_pow_self (by norm_num)
    nlinarith
  · exact Erdos573Pencil.ratio_bound (4 ^ N) _ (by positivity) (family_lower_bound N)

/-- The upper limit of `ex(n; {C_3, C_4}) / (n / 2) ^ (3 / 2)`, taken in the extended real
numbers, is at least `317 / (84 √14)`. -/
theorem limsup_lower_bound :
    ((317 / (84 * Real.sqrt 14) : ℝ) : EReal) ≤
      limsup (fun n : ℕ =>
        (((cycleExtremalNumber {3, 4} n : ℝ) / ((n : ℝ) / 2) ^ (3 / 2 : ℝ) : ℝ) : EReal)) atTop := by
  refine le_limsup_of_frequently_le ?_
  refine (frequently_lower_bound.and_eventually (eventually_gt_atTop 0)).mono ?_
  rintro n ⟨h, hn⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [EReal.coe_le_coe_iff, le_div_iff₀ (by positivity)]
  exact h

/-- The constant is larger than `1.0085`. -/
theorem constant_gt : (1.0085 : ℝ) < 317 / (84 * Real.sqrt 14) := by
  have h14 : Real.sqrt 14 < 3.7418 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpos : 0 < Real.sqrt 14 := Real.sqrt_pos.mpr (by norm_num)
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

end Erdos573
