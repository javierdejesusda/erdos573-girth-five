import Mathlib

/-!
# Labels, pieces and multipliers

`k` is the field with four elements, `K` a finite extension, `f : K → k` a nonzero linear map and
`c` an element of `K` outside `k`. The five hyperplanes of the pencil are the kernel of `f` and the
kernels of `x ↦ f ((c - a) * x)` for `a` in `k`. Each one is a multiple of the kernel of `f`.
-/

namespace Erdos573Pencil

section Field

variable {K : Type*} [Field K]

/-- Two vertices with two common neighbours: the coefficients or the labels agree. -/
lemma rect {a b x x' v w y y' : K}
    (h1 : v + y = (a * x)⁻¹) (h2 : v + y' = (a * x')⁻¹)
    (h3 : w + y = (b * x)⁻¹) (h4 : w + y' = (b * x')⁻¹) : a = b ∨ x = x' := by
  have h : (a⁻¹ - b⁻¹) * (x⁻¹ - x'⁻¹) = 0 := by
    rw [mul_inv] at h1 h2 h3 h4
    linear_combination h2 + h3 - h1 - h4
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl (inv_injective (sub_eq_zero.mp h))
  · exact Or.inr (inv_injective (sub_eq_zero.mp h))

/-- The equation of a triangle with one root, with denominators cleared. -/
lemma root_triangle_eq {m t x x' : K} (hm : m ≠ 0) (ht : t ≠ 0) (hx : x ≠ 0) (hx' : x' ≠ 0)
    (h : (m * x * x')⁻¹ = (t * x)⁻¹ + (t * x')⁻¹) : t = m * (x + x') := by
  have e0 : (m * x * x')⁻¹ * (m * x * x' * t) = t :=
    inv_mul_cancel_left₀ (mul_ne_zero (mul_ne_zero hm hx) hx') t
  have e1 : (t * x)⁻¹ * (m * x * x' * t) = m * x' := by
    rw [show m * x * x' * t = t * x * (m * x') by ring,
      inv_mul_cancel_left₀ (mul_ne_zero ht hx)]
  have e2 : (t * x')⁻¹ * (m * x * x' * t) = m * x := by
    rw [show m * x * x' * t = t * x' * (m * x) by ring,
      inv_mul_cancel_left₀ (mul_ne_zero ht hx')]
  calc t = (m * x * x')⁻¹ * (m * x * x' * t) := e0.symm
    _ = ((t * x)⁻¹ + (t * x')⁻¹) * (m * x * x' * t) := by rw [h]
    _ = m * (x + x') := by rw [add_mul, e1, e2]; ring

/-- The equation of a triangle of leaves, with denominators cleared. -/
lemma leaf_triangle_eq {m x y z : K} (hm : m ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : (m * x * y)⁻¹ + (m * y * z)⁻¹ + (m * z * x)⁻¹ = 0) : z + x + y = 0 := by
  have e1 : (m * x * y)⁻¹ * (m * x * y * z) = z :=
    inv_mul_cancel_left₀ (mul_ne_zero (mul_ne_zero hm hx) hy) z
  have e2 : (m * y * z)⁻¹ * (m * x * y * z) = x := by
    rw [show m * x * y * z = m * y * z * x by ring,
      inv_mul_cancel_left₀ (mul_ne_zero (mul_ne_zero hm hy) hz)]
  have e3 : (m * z * x)⁻¹ * (m * x * y * z) = y := by
    rw [show m * x * y * z = m * z * x * y by ring,
      inv_mul_cancel_left₀ (mul_ne_zero (mul_ne_zero hm hz) hx)]
  calc z + x + y = ((m * x * y)⁻¹ + (m * y * z)⁻¹ + (m * z * x)⁻¹) * (m * x * y * z) := by
        rw [add_mul, add_mul, e1, e2, e3]
    _ = 0 := by rw [h, zero_mul]

variable [CharP K 2]

lemma add_add_cancel_two (x y : K) : x + y + x = y := by
  linear_combination x * (CharTwo.two_eq_zero : (2 : K) = 0)

lemma add_add_cancel_two' (x y : K) : y + (x + y) = x := by
  linear_combination y * (CharTwo.two_eq_zero : (2 : K) = 0)

end Field

section Pieces

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (f : K →ₗ[k] k) (c : K)

/-- Two nonzero labels lie in the same piece. The piece of `x` is given by the point
`(f x : f (c * x))` of the projective line; labels with both values `0` belong to the piece of
the kernel of `f`. -/
def Same (x x' : K) : Prop :=
  x ≠ 0 ∧ x' ≠ 0 ∧ (f x = 0 ↔ f x' = 0) ∧ f x * f (c * x') = f x' * f (c * x)

variable {f c}

lemma Same.refl {x : K} (hx : x ≠ 0) : Same f c x x := ⟨hx, hx, Iff.rfl, rfl⟩

lemma Same.symm {x y : K} (h : Same f c x y) : Same f c y x :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩

lemma Same.trans {x y z : K} (h : Same f c x y) (h' : Same f c y z) : Same f c x z := by
  obtain ⟨hx, -, e, p⟩ := h
  obtain ⟨-, hz, e', p'⟩ := h'
  refine ⟨hx, hz, e.trans e', ?_⟩
  by_cases h0 : f y = 0
  · rw [e.mpr h0, e'.mp h0, zero_mul, zero_mul]
  · apply mul_left_cancel₀ h0
    linear_combination f z * p + f x * p'

variable (f c)

open scoped Classical in
/-- The multiplier of the piece of `x`: the piece lies in the kernel of `z ↦ f (mu f c x * z)`. -/
noncomputable def mu (x : K) : K :=
  if f x = 0 then 1 else c - algebraMap k K (f (c * x) / f x)

variable {f c}

lemma mu_ne_zero (hc : ∀ a : k, c ≠ algebraMap k K a) (x : K) : mu f c x ≠ 0 := by
  unfold mu
  split_ifs
  · exact one_ne_zero
  · exact sub_ne_zero.mpr (hc _)

lemma mu_congr {x x' : K} (h : Same f c x x') : mu f c x = mu f c x' := by
  obtain ⟨-, -, e, p⟩ := h
  unfold mu
  by_cases h0 : f x = 0
  · rw [ite_eq_left h0, ite_eq_left (e.mp h0)]
  · have h0' : f x' ≠ 0 := fun h => h0 (e.mpr h)
    have hq : f (c * x) / f x = f (c * x') / f x' := by
      rw [div_eq_div_iff h0 h0']
      linear_combination -p
    rw [ite_eq_right h0, ite_eq_right h0', hq]

lemma f_mu_mul {x x' : K} (h : Same f c x x') : f (mu f c x * x') = 0 := by
  obtain ⟨-, -, e, p⟩ := h
  unfold mu
  by_cases h0 : f x = 0
  · rw [ite_eq_left h0, one_mul]
    exact e.mp h0
  · rw [ite_eq_right h0, sub_mul, map_sub, ← Algebra.smul_def, map_smul, smul_eq_mul,
      div_mul_eq_mul_div, sub_eq_zero, eq_div_iff h0]
    linear_combination p

end Pieces

end Erdos573Pencil
