import Erdos573Pencil.Graph

/-!
# Counting pairs of labels

`wcard f c` is the number of elements of `W`, the common subspace of the five hyperplanes. All
counts are polynomials in this number `w`; for instance `K` has `16 * w` elements.
-/

namespace Erdos573Pencil

open Finset
open scoped Classical

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Fintype k] [Fintype K]
variable {f : K →ₗ[k] k} {c : K} {ρ : K → ℕ}

omit [Fintype k] [Fintype K] in
/-- A basis dual to the two functionals `x ↦ f x` and `x ↦ f (c * x)`. -/
lemma exists_dual_pair (hf : ∃ x, f x ≠ 0) (hc : ∀ a : k, c ≠ algebraMap k K a) :
    ∃ a b : K, f a = 0 ∧ f (c * a) = 1 ∧ f b = 1 ∧ f (c * b) = 0 := by
  obtain ⟨z, hz⟩ := hf
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, f x₀ = 1 :=
    ⟨(f z)⁻¹ • z, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hz]⟩
  have key : ∃ a, f a = 0 ∧ f (c * a) ≠ 0 := by
    by_contra H
    have H' : ∀ a, f a = 0 → f (c * a) = 0 := fun a ha => by
      by_contra h
      exact H ⟨a, ha, h⟩
    have h1 : ∀ x, f (c * x) = f x * f (c * x₀) := by
      intro x
      have h2 := H' (x - f x • x₀) (by
        rw [map_sub, map_smul, hx₀, smul_eq_mul, mul_one, sub_self])
      rw [mul_sub, map_sub, mul_smul_comm, map_smul, smul_eq_mul, sub_eq_zero] at h2
      exact h2
    have h3 : ∀ y, f ((c - algebraMap k K (f (c * x₀))) * y) = 0 := by
      intro y
      rw [sub_mul, map_sub, ← Algebra.smul_def, map_smul, smul_eq_mul, h1 y]
      ring
    have hd : c - algebraMap k K (f (c * x₀)) ≠ 0 := sub_ne_zero.mpr (hc _)
    have h4 := h3 ((c - algebraMap k K (f (c * x₀)))⁻¹ * x₀)
    rw [mul_inv_cancel_left₀ hd, hx₀] at h4
    exact one_ne_zero h4
  obtain ⟨a₀, h0, h1⟩ := key
  have ha : f ((f (c * a₀))⁻¹ • a₀) = 0 := by rw [map_smul, h0, smul_zero]
  have hca : f (c * ((f (c * a₀))⁻¹ • a₀)) = 1 := by
    rw [mul_smul_comm, map_smul, smul_eq_mul, inv_mul_cancel₀ h1]
  refine ⟨(f (c * a₀))⁻¹ • a₀, x₀ - f (c * x₀) • ((f (c * a₀))⁻¹ • a₀), ha, hca, ?_, ?_⟩
  · rw [map_sub, map_smul, ha, smul_zero, sub_zero, hx₀]
  · rw [mul_sub, map_sub, mul_smul_comm (f (c * x₀)) c, map_smul, hca, smul_eq_mul, mul_one,
      sub_self]

variable (f c) in
/-- The number of elements of the subspace `W`. -/
noncomputable def wcard : ℕ := #{x : K | f x = 0 ∧ f (c * x) = 0}

omit [Fintype k] in
lemma card_fiber (hf : ∃ x, f x ≠ 0) (hc : ∀ a : k, c ≠ algebraMap k K a) (α β : k) :
    #{x : K | f x = α ∧ f (c * x) = β} = wcard f c := by
  obtain ⟨a, b, ha, hca, hb, hcb⟩ := exists_dual_pair hf hc
  have hs1 : f (α • b + β • a) = α := by
    rw [map_add, map_smul, map_smul, ha, hb, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]
  have hs2 : f (c * (α • b + β • a)) = β := by
    rw [mul_add, map_add, mul_smul_comm, mul_smul_comm, map_smul, map_smul, hca, hcb, smul_eq_mul,
      smul_eq_mul, mul_one, mul_zero, zero_add]
  unfold wcard
  refine Finset.card_nbij' (fun x => x - (α • b + β • a)) (fun x => x + (α • b + β • a))
    ?_ ?_ ?_ ?_
  · intro x hx
    have hx' : f x = α ∧ f (c * x) = β := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩)
    · show f (x - (α • b + β • a)) = 0
      rw [map_sub, hs1, hx'.1, sub_self]
    · show f (c * (x - (α • b + β • a))) = 0
      rw [mul_sub, map_sub, hs2, hx'.2, sub_self]
  · intro x hx
    have hx' : f x = 0 ∧ f (c * x) = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩)
    · show f (x + (α • b + β • a)) = α
      rw [map_add, hs1, hx'.1, zero_add]
    · show f (c * (x + (α • b + β • a))) = β
      rw [mul_add, map_add, hs2, hx'.2, zero_add]
  · intro x _
    exact sub_add_cancel x _
  · intro x _
    exact add_sub_cancel_right x _

lemma card_level (hk : Fintype.card k = 4) (hf : ∃ x, f x ≠ 0)
    (hc : ∀ a : k, c ≠ algebraMap k K a) (α : k) :
    #{x : K | f x = α} = 4 * wcard f c := by
  refine (Finset.card_eq_sum_card_fiberwise (f := fun x => f (c * x))
    (t := (Finset.univ : Finset k)) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))).trans ?_
  have h : ∀ β ∈ (Finset.univ : Finset k),
      #{x ∈ {x : K | f x = α} | f (c * x) = β} = wcard f c := by
    intro β _
    rw [Finset.filter_filter]
    exact card_fiber hf hc α β
  refine (Finset.sum_congr rfl h).trans ?_
  rw [Finset.sum_const, Finset.card_univ, hk, smul_eq_mul]

lemma card_field (hk : Fintype.card k = 4) (hf : ∃ x, f x ≠ 0)
    (hc : ∀ a : k, c ≠ algebraMap k K a) : Fintype.card K = 16 * wcard f c := by
  have h : ∀ α ∈ (Finset.univ : Finset k),
      #{x ∈ (Finset.univ : Finset K) | f x = α} = 4 * wcard f c :=
    fun α _ => card_level hk hf hc α
  refine (Finset.card_univ (α := K)).symm.trans ?_
  refine (Finset.card_eq_sum_card_fiberwise (f := fun x => f x)
    (t := (Finset.univ : Finset k)) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))).trans ?_
  refine (Finset.sum_congr rfl h).trans ?_
  rw [Finset.sum_const, Finset.card_univ, hk, smul_eq_mul]
  ring

omit [Fintype k] in
/-- Labels on one line through the origin of the plane `(f x, f (c * x))`. -/
lemma card_ray (hf : ∃ x, f x ≠ 0) (hc : ∀ a : k, c ≠ algebraMap k K a) (S : Finset k) (l : k) :
    #{x : K | f x ∈ S ∧ f (c * x) = l * f x} = #S * wcard f c := by
  refine (Finset.card_eq_sum_card_fiberwise (f := fun x => f x) (t := S)
    (fun x hx => (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2.1)).trans ?_
  have h : ∀ α ∈ S,
      #{x ∈ {x : K | f x ∈ S ∧ f (c * x) = l * f x} | f x = α} = wcard f c := by
    intro α hα
    rw [Finset.filter_filter, ← card_fiber hf hc α (l * α)]
    refine congrArg Finset.card (Finset.filter_congr fun x _ => ⟨fun h => ?_, fun h => ?_⟩)
    · refine ⟨h.2, ?_⟩
      rw [h.1.2, h.2]
    · refine ⟨⟨?_, ?_⟩, h.1⟩
      · rw [h.1]
        exact hα
      · rw [h.2, h.1]
  refine (Finset.sum_congr rfl h).trans ?_
  rw [Finset.sum_const, smul_eq_mul]

lemma card_units (hk : Fintype.card k = 4) : #((Finset.univ : Finset k).erase 0) = 3 := by
  have h := Finset.card_erase_add_one (Finset.mem_univ (0 : k))
  rw [Finset.card_univ, hk] at h
  omega

omit [Fintype k] in
lemma same_zero : #{x' : K | Same f c 0 x'} = 0 :=
  Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ h => h.1 rfl)

omit [Fintype k] [Fintype K] in
lemma same_iff_of_eq_zero {x : K} (hx : x ≠ 0) (h0 : f x = 0) (x' : K) :
    Same f c x x' ↔ x' ≠ 0 ∧ f x' = 0 :=
  ⟨fun h => ⟨h.2.1, h.2.2.1.mp h0⟩, fun h =>
    ⟨hx, h.1, iff_of_true h0 h.2, by rw [h0, h.2, zero_mul, zero_mul]⟩⟩

omit [Fintype k] [Fintype K] in
lemma same_iff_of_ne_zero {x : K} (h0 : f x ≠ 0) (x' : K) :
    Same f c x x' ↔ f x' ≠ 0 ∧ f (c * x') = f (c * x) / f x * f x' := by
  constructor
  · rintro ⟨-, -, e, p⟩
    refine ⟨fun h => h0 (e.mpr h), ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff h0]
    linear_combination p
  · rintro ⟨h0', h⟩
    rw [div_mul_eq_mul_div, eq_div_iff h0] at h
    refine ⟨fun h => h0 (by rw [h, map_zero]), fun h => h0' (by rw [h, map_zero]),
      iff_of_false h0 h0', ?_⟩
    linear_combination h

lemma card_same_kernel (hk : Fintype.card k = 4) (hf : ∃ x, f x ≠ 0)
    (hc : ∀ a : k, c ≠ algebraMap k K a) {x : K} (hx : x ≠ 0) (h0 : f x = 0) :
    #{x' : K | Same f c x x'} + 1 = 4 * wcard f c := by
  have h : ({x' : K | Same f c x x'} : Finset K) = ({x' : K | f x' = 0} : Finset K).erase 0 := by
    ext x'
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter, same_iff_of_eq_zero hx h0]
    simp only [Finset.mem_univ, true_and]
  have m0 : (0 : K) ∈ ({x' : K | f x' = 0} : Finset K) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, map_zero f⟩
  rw [h, Finset.card_erase_add_one m0, card_level hk hf hc]

lemma card_same_other (hk : Fintype.card k = 4) (hf : ∃ x, f x ≠ 0)
    (hc : ∀ a : k, c ≠ algebraMap k K a) {x : K} (h0 : f x ≠ 0) :
    #{x' : K | Same f c x x'} = 3 * wcard f c := by
  rw [← card_units hk, ← card_ray hf hc _ (f (c * x) / f x)]
  refine congrArg Finset.card (Finset.filter_congr fun x' _ => ?_)
  rw [same_iff_of_ne_zero h0, Finset.mem_erase]
  simp only [Finset.mem_univ, and_true]

section Two

variable [CharP K 2]

omit [Fintype k] [Fintype K] in
lemma f_add_self (x : K) : f x + f x = 0 := by
  rw [← map_add, CharTwo.add_self_eq_zero, map_zero]

lemma card_triple_kernel (hk : Fintype.card k = 4) (hf : ∃ x, f x ≠ 0)
    (hc : ∀ a : k, c ≠ algebraMap k K a) {x : K} (hx : x ≠ 0) (h0 : f x = 0) :
    #{x' : K | Same f c x x' ∧ Same f c x (x + x')} + 2 = 4 * wcard f c := by
  have h : ({x' : K | Same f c x x' ∧ Same f c x (x + x')} : Finset K) =
      (({x' : K | f x' = 0} : Finset K).erase 0).erase x := by
    ext x'
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_erase, Finset.mem_filter,
      same_iff_of_eq_zero hx h0, same_iff_of_eq_zero hx h0]
    constructor
    · rintro ⟨-, ⟨h1, h2⟩, h3, -⟩
      refine ⟨fun h => h3 ?_, h1, Finset.mem_univ _, h2⟩
      rw [h, CharTwo.add_self_eq_zero]
    · rintro ⟨h1, h2, -, h3⟩
      refine ⟨Finset.mem_univ _, ⟨h2, h3⟩, fun h => h1 ?_, ?_⟩
      · exact (add_left_cancel (h.trans (CharTwo.add_self_eq_zero x).symm))
      · rw [map_add, h0, h3, add_zero]
  have m0 : (0 : K) ∈ ({x' : K | f x' = 0} : Finset K) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, map_zero f⟩
  have mx : x ∈ ({x' : K | f x' = 0} : Finset K).erase 0 :=
    Finset.mem_erase.mpr ⟨hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
  have e1 := Finset.card_erase_add_one mx
  have e2 := Finset.card_erase_add_one m0
  rw [card_level hk hf hc] at e2
  rw [h]
  omega

lemma card_triple_other (hk : Fintype.card k = 4) (hf : ∃ x, f x ≠ 0)
    (hc : ∀ a : k, c ≠ algebraMap k K a) {x : K} (h0 : f x ≠ 0) :
    #{x' : K | Same f c x x' ∧ Same f c x (x + x')} = 2 * wcard f c := by
  have hS : #(((Finset.univ : Finset k).erase 0).erase (f x)) = 2 := by
    have h1 := Finset.card_erase_add_one
      (Finset.mem_erase.mpr ⟨h0, Finset.mem_univ (f x)⟩ : f x ∈ (Finset.univ : Finset k).erase 0)
    rw [card_units hk] at h1
    omega
  rw [← hS, ← card_ray hf hc _ (f (c * x) / f x)]
  refine congrArg Finset.card (Finset.filter_congr fun x' _ => ?_)
  rw [same_iff_of_ne_zero h0, same_iff_of_ne_zero h0, Finset.mem_erase, Finset.mem_erase]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, -⟩
    refine ⟨⟨fun h => h3 ?_, h1, Finset.mem_univ _⟩, h2⟩
    rw [map_add, h, f_add_self]
  · rintro ⟨⟨h1, h2, -⟩, h3⟩
    refine ⟨⟨h2, h3⟩, fun h => h1 ?_, ?_⟩
    · rw [map_add] at h
      exact add_left_cancel (h.trans (f_add_self x).symm)
    · rw [mul_add, map_add, map_add, h3, mul_add, div_mul_cancel₀ _ h0]

end Two

/-- Sum of a function that is constant on the two kinds of nonzero labels. -/
lemma sum_labels (hk : Fintype.card k = 4) (hf : ∃ x, f x ≠ 0)
    (hc : ∀ a : k, c ≠ algebraMap k K a) (g : K → ℕ) (u v : ℕ) (hg0 : g 0 = 0)
    (hg1 : ∀ x, x ≠ 0 → f x = 0 → g x = u) (hg2 : ∀ x, f x ≠ 0 → g x = v) :
    ∑ x, g x + u = 4 * wcard f c * u + 12 * wcard f c * v := by
  have m0 : (0 : K) ∈ ({x : K | f x = 0} : Finset K) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, map_zero f⟩
  have hsplit : ∑ x ∈ {x : K | f x = 0}, g x + ∑ x ∈ {x : K | ¬ f x = 0}, g x = ∑ x, g x :=
    Finset.sum_filter_add_sum_filter_not _ _ g
  have hcount : #{x : K | f x = 0} + #{x : K | ¬ f x = 0} = #(Finset.univ : Finset K) :=
    Finset.card_filter_add_card_filter_not _
  rw [card_level hk hf hc, Finset.card_univ, card_field hk hf hc] at hcount
  have hcount' : #{x : K | ¬ f x = 0} = 12 * wcard f c := by omega
  have h1 : ∑ x ∈ {x : K | f x = 0}, g x = #(({x : K | f x = 0} : Finset K).erase 0) * u := by
    have e : ∀ x ∈ ({x : K | f x = 0} : Finset K).erase 0, g x = u := fun x hx =>
      hg1 x (Finset.mem_erase.mp hx).1 (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).2
    rw [← Finset.add_sum_erase _ g m0, hg0, zero_add, Finset.sum_congr rfl e,
      Finset.sum_const, smul_eq_mul]
  have h2 : ∑ x ∈ {x : K | ¬ f x = 0}, g x = 12 * wcard f c * v := by
    have e : ∀ x ∈ ({x : K | ¬ f x = 0} : Finset K), g x = v := fun x hx =>
      hg2 x (Finset.mem_filter.mp hx).2
    rw [Finset.sum_congr rfl e, Finset.sum_const, hcount', smul_eq_mul]
  have h3 := Finset.card_erase_add_one m0
  rw [card_level hk hf hc] at h3
  rw [← hsplit, h1, h2, ← h3]
  ring

omit [Field K] in
lemma card_pairs (R : K → K → Prop) :
    #{p : K × K | R p.1 p.2} = ∑ x, #{x' : K | R x x'} := by
  simp only [Finset.card_filter, Fintype.sum_prod_type]

section Triples

variable (f c ρ)

/-- Ordered pairs of labels whose sum completes a zero-sum triple in the piece. -/
def Triple (p : K × K) : Prop := Same f c p.1 p.2 ∧ Same f c p.1 (p.1 + p.2)

/-- The first element of the triple has the largest rank. -/
def Top1 (p : K × K) : Prop := ρ p.2 < ρ p.1 ∧ ρ (p.1 + p.2) < ρ p.1

/-- The second element of the triple has the largest rank. -/
def Top2 (p : K × K) : Prop := ρ p.1 < ρ p.2 ∧ ρ (p.1 + p.2) < ρ p.2

/-- The third element of the triple has the largest rank. -/
def Top3 (p : K × K) : Prop := ρ p.1 < ρ (p.1 + p.2) ∧ ρ p.2 < ρ (p.1 + p.2)

variable {f c ρ}
variable [CharP K 2]

omit [Fintype k] in
lemma card_top3_eq_top1 :
    #{p : K × K | Triple f c p ∧ Top3 ρ p} = #{p : K × K | Triple f c p ∧ Top1 ρ p} := by
  refine Finset.card_nbij' (fun p => (p.1 + p.2, p.1)) (fun p => (p.2, p.1 + p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    dsimp only at h1 h2 h3 h4
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h2.symm, ?_⟩, h3, ?_⟩)
    · show Same f c (x + y) (x + y + x)
      rw [add_add_cancel_two]
      exact h2.symm.trans h1
    · show ρ (x + y + x) < ρ (x + y)
      rw [add_add_cancel_two]
      exact h4
  · rintro ⟨x, y⟩ hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    dsimp only at h1 h2 h3 h4
    refine Finset.mem_coe.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h1.symm.trans h2, ?_⟩, ?_, ?_⟩)
    · show Same f c y (y + (x + y))
      rw [add_add_cancel_two']
      exact h1.symm
    · show ρ y < ρ (y + (x + y))
      rw [add_add_cancel_two']
      exact h3
    · show ρ (x + y) < ρ (y + (x + y))
      rw [add_add_cancel_two']
      exact h4
  · rintro ⟨x, y⟩ _
    exact Prod.ext rfl (add_add_cancel_two x y)
  · rintro ⟨x, y⟩ _
    exact Prod.ext (add_add_cancel_two' x y) rfl

omit [Fintype k] in
lemma card_top3_eq_top2 :
    #{p : K × K | Triple f c p ∧ Top3 ρ p} = #{p : K × K | Triple f c p ∧ Top2 ρ p} := by
  refine Finset.card_nbij' (fun p => (p.2, p.1 + p.2)) (fun p => (p.1 + p.2, p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    dsimp only at h1 h2 h3 h4
    refine Finset.mem_coe.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h1.symm.trans h2, ?_⟩, h4, ?_⟩)
    · show Same f c y (y + (x + y))
      rw [add_add_cancel_two']
      exact h1.symm
    · show ρ (y + (x + y)) < ρ (x + y)
      rw [add_add_cancel_two']
      exact h3
  · rintro ⟨x, y⟩ hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
    dsimp only at h1 h2 h3 h4
    refine Finset.mem_coe.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h2.symm, ?_⟩, ?_, ?_⟩)
    · show Same f c (x + y) (x + y + x)
      rw [add_add_cancel_two]
      exact h2.symm.trans h1
    · show ρ (x + y) < ρ (x + y + x)
      rw [add_add_cancel_two]
      exact h4
    · show ρ x < ρ (x + y + x)
      rw [add_add_cancel_two]
      exact h3
  · rintro ⟨x, y⟩ _
    exact Prod.ext (add_add_cancel_two' x y) rfl
  · rintro ⟨x, y⟩ _
    exact Prod.ext rfl (add_add_cancel_two x y)

omit [Fintype k] in
/-- Every triple has exactly one element of largest rank, so a third of the ordered pairs is
deleted. -/
lemma card_triple_eq (hρ : Function.Injective ρ) :
    #{p : K × K | Triple f c p} = 3 * #{p : K × K | Triple f c p ∧ Top3 ρ p} := by
  have h : #{p : K × K | Triple f c p} = #{p : K × K | Triple f c p ∧ Top1 ρ p} +
      #{p : K × K | Triple f c p ∧ Top2 ρ p} + #{p : K × K | Triple f c p ∧ Top3 ρ p} := by
    simp only [Finset.card_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : Triple f c p
    · obtain ⟨x, y⟩ := p
      have hx : x ≠ 0 := hp.1.1
      have hy : y ≠ 0 := hp.1.2.1
      have hxy : x + y ≠ 0 := hp.2.2.1
      have n1 : ρ x ≠ ρ y := hρ.ne fun h => hxy (by rw [h, CharTwo.add_self_eq_zero])
      have n2 : ρ x ≠ ρ (x + y) := hρ.ne fun h => hy (left_eq_add.mp h)
      have n3 : ρ y ≠ ρ (x + y) := hρ.ne fun h => hx (right_eq_add.mp h)
      have hcases : (Top1 ρ (x, y) ∧ ¬ Top2 ρ (x, y) ∧ ¬ Top3 ρ (x, y)) ∨
          (¬ Top1 ρ (x, y) ∧ Top2 ρ (x, y) ∧ ¬ Top3 ρ (x, y)) ∨
          (¬ Top1 ρ (x, y) ∧ ¬ Top2 ρ (x, y) ∧ Top3 ρ (x, y)) := by
        unfold Top1 Top2 Top3
        dsimp only
        omega
      rcases hcases with ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ <;> simp [hp, a, b, d]
    · simp [hp]
  rw [h, ← card_top3_eq_top1, ← card_top3_eq_top2]
  ring

/-- The number of ordered pairs of labels that give edges between leaves. -/
lemma card_good (hk : Fintype.card k = 4) (hf : ∃ x, f x ≠ 0)
    (hc : ∀ a : k, c ≠ algebraMap k K a) (hρ : Function.Injective ρ) :
    3 * ∑ x, #{x' : K | Good f c ρ x x'} + 12 * wcard f c = 116 * wcard f c ^ 2 + 1 := by
  have hw : 1 ≤ wcard f c := by
    have h := card_field hk hf hc
    have h' : 0 < Fintype.card K := Fintype.card_pos
    omega
  obtain ⟨u, hu⟩ : ∃ u, wcard f c = u + 1 := ⟨wcard f c - 1, by omega⟩
  -- all pairs in one piece
  have hM := sum_labels hk hf hc (fun x => #{x' : K | Same f c x x'}) (4 * u + 3) (3 * (u + 1))
    same_zero
    (fun x hx h0 => by have := card_same_kernel hk hf hc hx h0; omega)
    (fun x h0 => by have := card_same_other hk hf hc h0; omega)
  -- pairs whose sum lies in the piece
  have hP := sum_labels hk hf hc (fun x => #{x' : K | Same f c x x' ∧ Same f c x (x + x')})
    (4 * u + 2) (2 * (u + 1))
    (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ h => h.1.1 rfl))
    (fun x hx h0 => by have := card_triple_kernel hk hf hc hx h0; omega)
    (fun x h0 => by have := card_triple_other hk hf hc h0; omega)
  have hT := card_triple_eq (f := f) (c := c) hρ
  have hPT : #{p : K × K | Triple f c p} =
      ∑ x, #{x' : K | Same f c x x' ∧ Same f c x (x + x')} := by
    simp only [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => if_congr Iff.rfl rfl rfl
  have hND : ∑ x, #{x' : K | Same f c x x'} =
      ∑ x, #{x' : K | Good f c ρ x x'} + #{p : K × K | Triple f c p ∧ Top3 ρ p} := by
    have e1 : #{p : K × K | Same f c p.1 p.2} = ∑ x, #{x' : K | Same f c x x'} :=
      card_pairs fun x x' => Same f c x x'
    have e2 : #{p : K × K | Good f c ρ p.1 p.2} = ∑ x, #{x' : K | Good f c ρ x x'} :=
      card_pairs fun x x' => Good f c ρ x x'
    rw [← e1, ← e2]
    simp only [Finset.card_filter]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hiff : (Triple f c p ∧ Top3 ρ p) ↔ (Same f c p.1 p.2 ∧ Del f c ρ p.1 p.2) :=
      ⟨fun h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2.1, h.2.2.2⟩⟩
    by_cases h1 : Same f c p.1 p.2 <;> by_cases h2 : Del f c ρ p.1 p.2 <;>
      simp [hiff, Good, h1, h2]
  rw [← hPT, hT] at hP
  rw [hND] at hM
  rw [hu] at hM hP ⊢
  generalize ∑ x, #{x' : K | Good f c ρ x x'} = N at *
  generalize #{p : K × K | Triple f c p ∧ Top3 ρ p} = D at *
  nlinarith [hM, hP]

end Triples

end Erdos573Pencil
