import Erdos573Pencil.Algebra

/-!
# The graph, and why it has no triangle and no four-cycle

Roots are pairs `(t, v)` with `t = 0` or `f t ≠ 0`; leaves are pairs `(x, y)` with `x` and `y` in
`K`. In the paper version a root is `(u, v)` with `u = t⁻¹` and a leaf is `(r, y)` with `r = x⁻¹`.
-/

namespace Erdos573Pencil

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

section Defs

variable (f : K →ₗ[k] k) (c : K) (ρ : K → ℕ)

/-- The pair `{x, x'}` is deleted: `x + x'` lies in the same piece and has the largest rank. -/
def Del (x x' : K) : Prop :=
  Same f c x (x + x') ∧ ρ x < ρ (x + x') ∧ ρ x' < ρ (x + x')

/-- The labels `x` and `x'` give edges between leaves. -/
def Good (x x' : K) : Prop := Same f c x x' ∧ ¬ Del f c ρ x x'

/-- First coordinates of the roots. -/
abbrev RootLabel := {t : K // t = 0 ∨ f t ≠ 0}

/-- Vertices: roots and leaves. -/
abbrev Vertex := (RootLabel f × K) ⊕ (K × K)

/-- Adjacency. -/
def adj : Vertex f → Vertex f → Prop
  | .inl _, .inl _ => False
  | .inl r, .inr l => r.2 + l.2 = (r.1.1 * l.1)⁻¹
  | .inr l, .inl r => r.2 + l.2 = (r.1.1 * l.1)⁻¹
  | .inr l, .inr l' => Good f c ρ l.1 l'.1 ∧ l.2 + l'.2 = (mu f c l.1 * l.1 * l'.1)⁻¹

end Defs

variable {f : K →ₗ[k] k} {c : K} {ρ : K → ℕ}

lemma Good.symm {x x' : K} (h : Good f c ρ x x') : Good f c ρ x' x := by
  refine ⟨h.1.symm, fun hd => h.2 ?_⟩
  obtain ⟨h1, h2, h3⟩ := hd
  rw [add_comm x' x] at h1 h2 h3
  exact ⟨h.1.trans h1, h3, h2⟩

lemma adj_symm (a b : Vertex f) (h : adj f c ρ a b) : adj f c ρ b a := by
  rcases a with r | l <;> rcases b with r' | l'
  · exact h
  · exact h
  · exact h
  · obtain ⟨hg, he⟩ := h
    refine ⟨hg.symm, ?_⟩
    rw [add_comm, he, mu_congr hg.1]
    congr 1
    ring

variable [CharP K 2]

lemma adj_irrefl (hc : ∀ a : k, c ≠ algebraMap k K a) (a : Vertex f) : ¬ adj f c ρ a a := by
  rcases a with r | l
  · exact fun h => h
  · rintro ⟨hg, he⟩
    rw [CharTwo.add_self_eq_zero] at he
    exact inv_ne_zero (mul_ne_zero (mul_ne_zero (mu_ne_zero hc _) hg.1.1) hg.1.1) he.symm

variable (f c ρ) in
/-- The graph. -/
def graph (hc : ∀ a : k, c ≠ algebraMap k K a) : SimpleGraph (Vertex f) where
  Adj := adj f c ρ
  symm := ⟨adj_symm⟩
  loopless := ⟨adj_irrefl hc⟩

/-- No triangle with exactly one root. -/
lemma no_root_triangle (hc : ∀ a : k, c ≠ algebraMap k K a) (r : RootLabel f × K) (l l' : K × K)
    (h1 : adj f c ρ (.inl r) (.inr l)) (h2 : adj f c ρ (.inl r) (.inr l'))
    (h3 : adj f c ρ (.inr l) (.inr l')) : False := by
  obtain ⟨⟨t, ht⟩, v⟩ := r
  obtain ⟨x, y⟩ := l
  obtain ⟨x', y'⟩ := l'
  obtain ⟨⟨hs, -⟩, h3⟩ := h3
  change v + y = (t * x)⁻¹ at h1
  change v + y' = (t * x')⁻¹ at h2
  change y + y' = (mu f c x * x * x')⁻¹ at h3
  change Same f c x x' at hs
  have hm : mu f c x ≠ 0 := mu_ne_zero hc x
  have hx : x ≠ 0 := hs.1
  have hx' : x' ≠ 0 := hs.2.1
  have h4 : (mu f c x * x * x')⁻¹ = (t * x)⁻¹ + (t * x')⁻¹ := by
    linear_combination h1 + h2 - h3 - v * (CharTwo.two_eq_zero : (2 : K) = 0)
  by_cases ht0 : t = 0
  · rw [ht0, zero_mul, zero_mul, inv_zero, add_zero] at h4
    exact inv_ne_zero (mul_ne_zero (mul_ne_zero hm hx) hx') h4
  · have e : t = mu f c x * (x + x') := root_triangle_eq hm ht0 hx hx' h4
    have hft : f t = 0 := by
      rw [e, mul_add, map_add, f_mu_mul (Same.refl hx), f_mu_mul hs, add_zero]
    exact ht.elim ht0 (fun h => h hft)

/-- No triangle of leaves. -/
lemma no_leaf_triangle (hc : ∀ a : k, c ≠ algebraMap k K a) (hρ : Function.Injective ρ)
    (l₁ l₂ l₃ : K × K) (h12 : adj f c ρ (.inr l₁) (.inr l₂))
    (h23 : adj f c ρ (.inr l₂) (.inr l₃)) (h31 : adj f c ρ (.inr l₃) (.inr l₁)) : False := by
  obtain ⟨x₁, y₁⟩ := l₁
  obtain ⟨x₂, y₂⟩ := l₂
  obtain ⟨x₃, y₃⟩ := l₃
  obtain ⟨⟨s12, d12⟩, e12⟩ := h12
  obtain ⟨⟨s23, d23⟩, e23⟩ := h23
  obtain ⟨⟨s31, d31⟩, e31⟩ := h31
  dsimp only at s12 d12 e12 s23 d23 e23 s31 d31 e31
  have h20 : (2 : K) = 0 := CharTwo.two_eq_zero
  have hm : mu f c x₁ ≠ 0 := mu_ne_zero hc x₁
  rw [← mu_congr s12] at e23
  rw [mu_congr s31] at e31
  have hx1 : x₁ ≠ 0 := s12.1
  have hx2 : x₂ ≠ 0 := s23.1
  have hx3 : x₃ ≠ 0 := s31.1
  have hs : (mu f c x₁ * x₁ * x₂)⁻¹ + (mu f c x₁ * x₂ * x₃)⁻¹ + (mu f c x₁ * x₃ * x₁)⁻¹ = 0 := by
    linear_combination (y₁ + y₂ + y₃) * h20 - e12 - e23 - e31
  have hz : x₃ + x₁ + x₂ = 0 := leaf_triangle_eq hm hx1 hx2 hx3 hs
  have a3 : x₁ + x₂ = x₃ := by linear_combination hz - x₃ * h20
  have a1 : x₂ + x₃ = x₁ := by linear_combination hz - x₁ * h20
  have a2 : x₃ + x₁ = x₂ := by linear_combination hz - x₂ * h20
  have n12 : ρ x₁ ≠ ρ x₂ := hρ.ne fun h => hx3 (by
    rw [← a3, h]; exact CharTwo.add_self_eq_zero _)
  have n23 : ρ x₂ ≠ ρ x₃ := hρ.ne fun h => hx1 (by
    rw [← a1, h]; exact CharTwo.add_self_eq_zero _)
  have n31 : ρ x₃ ≠ ρ x₁ := hρ.ne fun h => hx2 (by
    rw [← a2, h]; exact CharTwo.add_self_eq_zero _)
  unfold Del at d12 d23 d31
  rw [a3] at d12
  rw [a1] at d23
  rw [a2] at d31
  have m3 : ¬ (ρ x₁ < ρ x₃ ∧ ρ x₂ < ρ x₃) := fun h => d12 ⟨s31.symm, h.1, h.2⟩
  have m1 : ¬ (ρ x₂ < ρ x₁ ∧ ρ x₃ < ρ x₁) := fun h => d23 ⟨s12.symm, h.1, h.2⟩
  have m2 : ¬ (ρ x₃ < ρ x₂ ∧ ρ x₁ < ρ x₂) := fun h => d31 ⟨s23.symm, h.1, h.2⟩
  omega

theorem no_triangle (hc : ∀ a : k, c ≠ algebraMap k K a) (hρ : Function.Injective ρ)
    (a b d : Vertex f) (hab : adj f c ρ a b) (hbd : adj f c ρ b d) (hda : adj f c ρ d a) :
    False := by
  rcases a with r₁ | l₁ <;> rcases b with r₂ | l₂ <;> rcases d with r₃ | l₃
  · exact hab
  · exact hab
  · exact hda
  · exact no_root_triangle hc r₁ l₂ l₃ hab (adj_symm _ _ hda) hbd
  · exact hbd
  · exact no_root_triangle hc r₂ l₃ l₁ hbd (adj_symm _ _ hab) hda
  · exact no_root_triangle hc r₃ l₁ l₂ hda (adj_symm _ _ hbd) hab
  · exact no_leaf_triangle hc hρ l₁ l₂ l₃ hab hbd hda

omit [CharP K 2] in
/-- Two roots have at most one common neighbour. -/
lemma root_root (r r' : RootLabel f × K) (l l' : K × K) (hr : r ≠ r') (hl : l ≠ l')
    (h1 : adj f c ρ (.inl r) (.inr l)) (h2 : adj f c ρ (.inl r) (.inr l'))
    (h3 : adj f c ρ (.inl r') (.inr l)) (h4 : adj f c ρ (.inl r') (.inr l')) : False := by
  obtain ⟨⟨t, ht⟩, v⟩ := r
  obtain ⟨⟨t', ht'⟩, v'⟩ := r'
  obtain ⟨x, y⟩ := l
  obtain ⟨x', y'⟩ := l'
  change v + y = (t * x)⁻¹ at h1
  change v + y' = (t * x')⁻¹ at h2
  change v' + y = (t' * x)⁻¹ at h3
  change v' + y' = (t' * x')⁻¹ at h4
  rcases rect h1 h2 h3 h4 with h | h
  · subst h
    have hv : v = v' := add_right_cancel (h1.trans h3.symm)
    subst hv
    exact hr rfl
  · subst h
    exact hl (congrArg (Prod.mk x) (add_left_cancel (h1.trans h2.symm)))

omit [CharP K 2] in
/-- A root and a leaf have at most one common neighbour. -/
lemma root_leaf (hc : ∀ a : k, c ≠ algebraMap k K a) (r : RootLabel f × K) (l l₁ l₂ : K × K)
    (hl : l₁ ≠ l₂)
    (h1 : adj f c ρ (.inl r) (.inr l₁)) (h2 : adj f c ρ (.inl r) (.inr l₂))
    (h3 : adj f c ρ (.inr l) (.inr l₁)) (h4 : adj f c ρ (.inr l) (.inr l₂)) : False := by
  obtain ⟨⟨t, ht⟩, v⟩ := r
  obtain ⟨s, z⟩ := l
  obtain ⟨x, y⟩ := l₁
  obtain ⟨x', y'⟩ := l₂
  obtain ⟨⟨hs, -⟩, h3⟩ := h3
  obtain ⟨-, h4⟩ := h4
  change v + y = (t * x)⁻¹ at h1
  change v + y' = (t * x')⁻¹ at h2
  change z + y = (mu f c s * s * x)⁻¹ at h3
  change z + y' = (mu f c s * s * x')⁻¹ at h4
  have hs0 : s ≠ 0 := hs.1
  rcases rect h1 h2 h3 h4 with h | h
  · have hft : f t = 0 := by rw [h]; exact f_mu_mul (Same.refl hs0)
    have ht0 : t ≠ 0 := by rw [h]; exact mul_ne_zero (mu_ne_zero hc s) hs0
    exact ht.elim ht0 (fun h => h hft)
  · subst h
    exact hl (congrArg (Prod.mk x) (add_left_cancel (h1.trans h2.symm)))

omit [CharP K 2] in
/-- Two leaves have at most one common neighbour among the leaves. -/
lemma leaf_leaf (hc : ∀ a : k, c ≠ algebraMap k K a) (a b p q : K × K) (hab : a ≠ b)
    (hpq : p ≠ q)
    (h1 : adj f c ρ (.inr a) (.inr p)) (h2 : adj f c ρ (.inr a) (.inr q))
    (h3 : adj f c ρ (.inr b) (.inr p)) (h4 : adj f c ρ (.inr b) (.inr q)) : False := by
  obtain ⟨s, z⟩ := a
  obtain ⟨s', z'⟩ := b
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  obtain ⟨⟨hs, -⟩, h1⟩ := h1
  obtain ⟨-, h2⟩ := h2
  obtain ⟨⟨hs', -⟩, h3⟩ := h3
  obtain ⟨-, h4⟩ := h4
  dsimp only at hs hs' h1 h2 h3 h4
  have hmu : mu f c s' = mu f c s := (mu_congr hs').trans (mu_congr hs).symm
  rw [hmu] at h3 h4
  rcases rect h1 h2 h3 h4 with h | h
  · have hss : s = s' := mul_left_cancel₀ (mu_ne_zero hc s) h
    subst hss
    exact hab (congrArg (Prod.mk s) (add_right_cancel (h1.trans h3.symm)))
  · subst h
    exact hpq (congrArg (Prod.mk x) (add_left_cancel (h1.trans h2.symm)))

omit [CharP K 2] in
/-- Two different vertices have at most one common neighbour. -/
theorem no_two_common (hc : ∀ a : k, c ≠ algebraMap k K a) (a b p q : Vertex f) (hab : a ≠ b)
    (hpq : p ≠ q) (h1 : adj f c ρ a p) (h2 : adj f c ρ a q) (h3 : adj f c ρ b p)
    (h4 : adj f c ρ b q) : False := by
  rcases a with r | l
  · rcases p with r' | p
    · exact h1
    rcases q with r' | q
    · exact h2
    rcases b with r₂ | l₂
    · exact root_root r r₂ p q (fun h => hab (congrArg Sum.inl h))
        (fun h => hpq (congrArg Sum.inr h)) h1 h2 h3 h4
    · exact root_leaf hc r l₂ p q (fun h => hpq (congrArg Sum.inr h)) h1 h2 h3 h4
  · rcases b with r₂ | l₂
    · rcases p with r' | p
      · exact h3
      rcases q with r' | q
      · exact h4
      exact root_leaf hc r₂ l p q (fun h => hpq (congrArg Sum.inr h)) h3 h4 h1 h2
    · have hl : l ≠ l₂ := fun h => hab (congrArg Sum.inr h)
      rcases p with r₁ | p <;> rcases q with r₂ | q
      · exact root_root r₁ r₂ l l₂ (fun h => hpq (congrArg Sum.inl h)) hl
          (adj_symm _ _ h1) (adj_symm _ _ h3) (adj_symm _ _ h2) (adj_symm _ _ h4)
      · exact root_leaf hc r₁ q l l₂ hl
          (adj_symm _ _ h1) (adj_symm _ _ h3) (adj_symm _ _ h2) (adj_symm _ _ h4)
      · exact root_leaf hc r₂ p l l₂ hl
          (adj_symm _ _ h2) (adj_symm _ _ h4) (adj_symm _ _ h1) (adj_symm _ _ h3)
      · exact leaf_leaf hc l l₂ p q hl (fun h => hpq (congrArg Sum.inr h)) h1 h2 h3 h4

theorem graph_free_C3 (hc : ∀ a : k, c ≠ algebraMap k K a) (hρ : Function.Injective ρ) :
    (SimpleGraph.cycleGraph 3).Free (graph f c ρ hc) := by
  intro ⟨g⟩
  have h01 : (graph f c ρ hc).Adj (g 0) (g 1) := g.toHom.map_adj (by decide)
  have h12 : (graph f c ρ hc).Adj (g 1) (g 2) := g.toHom.map_adj (by decide)
  have h20 : (graph f c ρ hc).Adj (g 2) (g 0) := g.toHom.map_adj (by decide)
  exact no_triangle hc hρ _ _ _ h01 h12 h20

theorem graph_free_C4 (hc : ∀ a : k, c ≠ algebraMap k K a) :
    (SimpleGraph.cycleGraph 4).Free (graph f c ρ hc) := by
  intro ⟨g⟩
  have h01 : (graph f c ρ hc).Adj (g 0) (g 1) := g.toHom.map_adj (by decide)
  have h12 : (graph f c ρ hc).Adj (g 1) (g 2) := g.toHom.map_adj (by decide)
  have h23 : (graph f c ρ hc).Adj (g 2) (g 3) := g.toHom.map_adj (by decide)
  have h30 : (graph f c ρ hc).Adj (g 3) (g 0) := g.toHom.map_adj (by decide)
  have h02 : g 0 ≠ g 2 := g.injective.ne (by decide)
  have h13 : g 1 ≠ g 3 := g.injective.ne (by decide)
  exact no_two_common hc _ _ _ _ h02 h13 h01 (adj_symm _ _ h30) (adj_symm _ _ h12) h23

end Erdos573Pencil
