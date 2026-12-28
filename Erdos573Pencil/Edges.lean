import Erdos573Pencil.Counting

/-!
# Numbers of vertices and edges
-/

namespace Erdos573Pencil

open Finset
open scoped Classical

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Fintype k] [Fintype K] [CharP K 2]
variable {f : K →ₗ[k] k} {c : K} {ρ : K → ℕ}

omit [CharP K 2] in
/-- A linear equation in one unknown, with a side condition, has one solution or none. -/
lemma sum_equation (Q : Prop) (P : K → Prop) (v d : K) (h : ∀ y, P y ↔ Q ∧ v + y = d) :
    ∑ y, (if P y then 1 else 0) = if Q then 1 else 0 := by
  by_cases hQ : Q
  · rw [ite_eq_left hQ, Finset.sum_eq_single (d - v)]
    · exact ite_eq_left ((h _).mpr ⟨hQ, by ring⟩)
    · intro y _ hy
      exact ite_eq_right fun hp => hy (by rw [← ((h y).mp hp).2]; ring)
    · intro hn
      exact absurd (Finset.mem_univ _) hn
  · rw [ite_eq_right hQ]
    exact Finset.sum_eq_zero fun y _ => ite_eq_right fun hp => hQ ((h y).mp hp).1

omit [Fintype k] in
lemma degree_eq_sum (hc : ∀ a : k, c ≠ algebraMap k K a) (a : Vertex f) :
    (graph f c ρ hc).degree a = ∑ b, if adj f c ρ a b then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter]
  exact Finset.sum_congr rfl fun b _ => if_congr Iff.rfl rfl rfl

omit [Fintype k] in
lemma degree_root (hc : ∀ a : k, c ≠ algebraMap k K a) (r : RootLabel f × K) :
    (graph f c ρ hc).degree (.inl r) = Fintype.card K := by
  have h1 : ∑ r' : RootLabel f × K, (if adj f c ρ (.inl r) (.inl r') then 1 else 0) = 0 :=
    Finset.sum_eq_zero fun r' _ => ite_eq_right fun h => h
  have h2 : ∀ x ∈ (Finset.univ : Finset K),
      ∑ y : K, (if adj f c ρ (.inl r) (.inr (x, y)) then 1 else 0) = 1 := fun x _ =>
    (sum_equation True (fun y => adj f c ρ (.inl r) (.inr (x, y))) r.2 ((r.1.1 * x)⁻¹)
      (fun _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩)).trans (ite_eq_left trivial)
  have h3 : ∑ l : K × K, (if adj f c ρ (.inl r) (.inr l) then 1 else 0) = Fintype.card K := by
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl h2).trans ?_
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  rw [degree_eq_sum, Fintype.sum_sum_type]
  exact (congrArg₂ (· + ·) h1 h3).trans (zero_add _)

omit [Fintype k] in
lemma degree_leaf (hc : ∀ a : k, c ≠ algebraMap k K a) (l : K × K) :
    (graph f c ρ hc).degree (.inr l) =
      Fintype.card (RootLabel f) + #{x' : K | Good f c ρ l.1 x'} := by
  have h1 : ∀ t ∈ (Finset.univ : Finset (RootLabel f)),
      ∑ v : K, (if adj f c ρ (.inr l) (.inl (t, v)) then 1 else 0) = 1 := fun t _ =>
    (sum_equation True (fun v => adj f c ρ (.inr l) (.inl (t, v))) l.2 ((t.1 * l.1)⁻¹)
      (fun _ => ⟨fun h => ⟨trivial, (add_comm _ _).trans h⟩,
        fun h => (add_comm _ _).trans h.2⟩)).trans (ite_eq_left trivial)
  have h2 : ∀ x ∈ (Finset.univ : Finset K),
      ∑ y : K, (if adj f c ρ (.inr l) (.inr (x, y)) then 1 else 0) =
        if Good f c ρ l.1 x then 1 else 0 := fun x _ =>
    sum_equation (Good f c ρ l.1 x) (fun y => adj f c ρ (.inr l) (.inr (x, y))) l.2
      ((mu f c l.1 * l.1 * x)⁻¹) (fun _ => Iff.rfl)
  have h3 : ∑ r : RootLabel f × K, (if adj f c ρ (.inr l) (.inl r) then 1 else 0) =
      Fintype.card (RootLabel f) := by
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl h1).trans ?_
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  have h4 : ∑ l' : K × K, (if adj f c ρ (.inr l) (.inr l') then 1 else 0) =
      #{x' : K | Good f c ρ l.1 x'} := by
    rw [Fintype.sum_prod_type, Finset.card_filter]
    exact Finset.sum_congr rfl h2
  rw [degree_eq_sum, Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) h3 h4

omit [CharP K 2] in
lemma card_rootLabel (hk : Fintype.card k = 4) (hf : ∃ x, f x ≠ 0)
    (hc : ∀ a : k, c ≠ algebraMap k K a) :
    Fintype.card (RootLabel f) = 12 * wcard f c + 1 := by
  have hcount : #{x : K | f x = 0} + #{x : K | ¬ f x = 0} = #(Finset.univ : Finset K) :=
    Finset.card_filter_add_card_filter_not _
  rw [card_level hk hf hc, Finset.card_univ, card_field hk hf hc] at hcount
  have h : ({t : K | t = 0 ∨ f t ≠ 0} : Finset K) = insert 0 ({t : K | ¬ f t = 0} : Finset K) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, ne_eq]
  have h0 : (0 : K) ∉ ({t : K | ¬ f t = 0} : Finset K) := fun h =>
    (Finset.mem_filter.mp h).2 (map_zero f)
  have e : Fintype.card (RootLabel f) = #{t : K | t = 0 ∨ f t ≠ 0} := Fintype.card_subtype _
  rw [e, h, Finset.card_insert_of_notMem h0]
  omega

omit [CharP K 2] in
lemma card_vertex (hk : Fintype.card k = 4) (hf : ∃ x, f x ≠ 0)
    (hc : ∀ a : k, c ≠ algebraMap k K a) :
    Fintype.card (Vertex f) = 16 * wcard f c * (28 * wcard f c + 1) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, card_rootLabel hk hf hc,
    card_field hk hf hc]
  ring

theorem card_edges (hk : Fintype.card k = 4) (hf : ∃ x, f x ≠ 0)
    (hc : ∀ a : k, c ≠ algebraMap k K a) (hρ : Function.Injective ρ) :
    3 * #(graph f c ρ hc).edgeFinset =
      wcard f c * (10144 * wcard f c ^ 2 + 672 * wcard f c + 8) := by
  have h1 : ∑ r : RootLabel f × K, (graph f c ρ hc).degree (.inl r) =
      Fintype.card (RootLabel f) * Fintype.card K * Fintype.card K := by
    refine (Finset.sum_congr rfl fun r _ => degree_root hc r).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul]
  have h2 : ∑ l : K × K, (graph f c ρ hc).degree (.inr l) =
      Fintype.card K * (Fintype.card K * Fintype.card (RootLabel f)) +
        Fintype.card K * ∑ x, #{x' : K | Good f c ρ x x'} := by
    refine (Finset.sum_congr rfl fun l _ => degree_leaf hc l).trans ?_
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_add]
  have h := (graph f c ρ hc).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, h1, h2, card_rootLabel hk hf hc, card_field hk hf hc] at h
  have hN := card_good hk hf hc hρ
  generalize ∑ x, #{x' : K | Good f c ρ x x'} = N at *
  generalize #(graph f c ρ hc).edgeFinset = E at *
  generalize wcard f c = w at *
  have hN' := congrArg (fun z => 16 * w * z) hN
  nlinarith [h, hN']

end Erdos573Pencil
