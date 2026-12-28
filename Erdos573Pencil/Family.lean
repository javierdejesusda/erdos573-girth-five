import Erdos573Pencil.Edges

/-!
# The family of graphs on `Fin n`
-/

namespace Erdos573Pencil

open scoped Classical

/-- The graph for a pair of finite fields, on the vertex set `Fin n`. -/
theorem exists_graph_of_fields {k K : Type*} [Field k] [Field K] [Algebra k K] [Fintype k]
    [Fintype K] [CharP K 2] (hk : Fintype.card k = 4) (w : ℕ) (hK : Fintype.card K = 16 * w) :
    ∃ G : SimpleGraph (Fin (16 * w * (28 * w + 1))),
      (SimpleGraph.cycleGraph 3).Free G ∧ (SimpleGraph.cycleGraph 4).Free G ∧
        3 * G.edgeFinset.card = w * (10144 * w ^ 2 + 672 * w + 8) := by
  have hpos : 0 < Fintype.card K := Fintype.card_pos
  obtain ⟨c, hc⟩ : ∃ c : K, ∀ a : k, c ≠ algebraMap k K a := by
    by_contra H
    have hs : Function.Surjective (algebraMap k K) := fun c => by
      by_contra h
      exact H ⟨c, fun a ha => h ⟨a, ha.symm⟩⟩
    have := Fintype.card_le_of_surjective _ hs
    omega
  obtain ⟨f, hf⟩ : ∃ f : K →ₗ[k] k, ∃ x, f x ≠ 0 := by
    let b := Module.Free.chooseBasis k K
    have hne : Nonempty (Module.Free.ChooseBasisIndex k K) := b.index_nonempty
    let i := Classical.arbitrary (Module.Free.ChooseBasisIndex k K)
    refine ⟨b.coord i, b i, ?_⟩
    rw [Module.Basis.coord_apply, b.repr_self, Finsupp.single_eq_same]
    exact one_ne_zero
  let ρ : K → ℕ := fun x => (Fintype.equivFin K x : ℕ)
  have hρ : Function.Injective ρ := fun x y h => (Fintype.equivFin K).injective (Fin.ext h)
  have hw : wcard f c = w := by
    have := card_field hk hf hc
    omega
  have hV : Fintype.card (Vertex f) = 16 * w * (28 * w + 1) := by
    rw [card_vertex hk hf hc, hw]
  let e := (graph f c ρ hc).overFinIso hV
  refine ⟨(graph f c ρ hc).overFin hV, ?_, ?_, ?_⟩
  · exact (SimpleGraph.free_congr_right e).mp (graph_free_C3 hc hρ)
  · exact (SimpleGraph.free_congr_right e).mp (graph_free_C4 hc)
  · have hE := card_edges hk hf hc hρ
    rw [hw] at hE
    have he : (graph f c ρ hc).edgeFinset.card = ((graph f c ρ hc).overFin hV).edgeFinset.card := by
      convert e.card_edgeFinset_eq
    rw [← he]
    exact hE

/-- The field with four elements. -/
abbrev F4 := GaloisField 2 2

/-- The field with `4 ^ (i + 2)` elements, as an extension of `F4`. -/
abbrev BigField (i : ℕ) := FiniteField.Extension F4 2 (i + 2)

/-- For every `i` there is a graph without triangles and four-cycles with
`16 w (28 w + 1)` vertices and `w (10144 w ^ 2 + 672 w + 8) / 3` edges, where `w = 4 ^ i`. In terms
of `q = 16 w` these are `q (7 q + 4) / 4` vertices and `q (317 q ^ 2 + 336 q + 64) / 384` edges. -/
theorem exists_graph (i : ℕ) :
    ∃ G : SimpleGraph (Fin (16 * 4 ^ i * (28 * 4 ^ i + 1))),
      (SimpleGraph.cycleGraph 3).Free G ∧ (SimpleGraph.cycleGraph 4).Free G ∧
        3 * G.edgeFinset.card = 4 ^ i * (10144 * (4 ^ i) ^ 2 + 672 * 4 ^ i + 8) := by
  let : Fintype F4 := Fintype.ofFinite F4
  let : Fintype (BigField i) := Fintype.ofFinite (BigField i)
  have hk' : Nat.card F4 = 4 := by
    rw [GaloisField.card 2 2 two_ne_zero]
    norm_num
  have hk : Fintype.card F4 = 4 := by rw [← Nat.card_eq_fintype_card, hk']
  have hK : Fintype.card (BigField i) = 16 * 4 ^ i := by
    rw [← Nat.card_eq_fintype_card, FiniteField.natCard_extension F4 2 (i + 2), hk', pow_add]
    ring
  have : CharP (BigField i) 2 :=
    charP_of_injective_algebraMap (algebraMap F4 (BigField i)).injective 2
  exact exists_graph_of_fields hk (4 ^ i) hK

/-- The constant is met by every member of the family, without a limit. -/
theorem ratio_bound (w E : ℕ) (hw : 0 < w)
    (hE : w * (10144 * w ^ 2 + 672 * w + 8) ≤ 3 * E) :
    317 / (84 * Real.sqrt 14) * (((16 * w * (28 * w + 1) : ℕ) : ℝ) / 2) ^ (3 / 2 : ℝ) ≤ (E : ℝ) := by
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw
  have hE' : (w : ℝ) * (10144 * (w : ℝ) ^ 2 + 672 * w + 8) / 3 ≤ E := by
    have h : ((w * (10144 * w ^ 2 + 672 * w + 8) : ℕ) : ℝ) ≤ ((3 * E : ℕ) : ℝ) := by
      exact_mod_cast hE
    push_cast at h
    linarith
  refine le_trans ?_ hE'
  have hn : (((16 * w * (28 * w + 1) : ℕ) : ℝ) / 2) = 8 * w * (28 * w + 1) := by
    push_cast
    ring
  rw [hn]
  have hx : (0 : ℝ) ≤ 8 * w * (28 * w + 1) := by positivity
  have hpow : ((8 * (w : ℝ) * (28 * w + 1)) ^ (3 / 2 : ℝ)) ^ 2 = (8 * (w : ℝ) * (28 * w + 1)) ^ 3 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx, ← Real.rpow_natCast _ 3]
    norm_num
  have hC : (317 / (84 * Real.sqrt 14)) ^ 2 = 100489 / 98784 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14)]
    norm_num
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
  rw [mul_pow, hpow, hC]
  have hdiff : ((w : ℝ) * (10144 * (w : ℝ) ^ 2 + 672 * w + 8) / 3) ^ 2 -
      100489 / 98784 * (8 * (w : ℝ) * (28 * w + 1)) ^ 3 =
      2028800 / 7 * (w : ℝ) ^ 5 + 10786624 / 441 * (w : ℝ) ^ 4 +
        2080112 / 3087 * (w : ℝ) ^ 3 + 64 / 9 * (w : ℝ) ^ 2 := by
    ring
  have hnn : (0 : ℝ) ≤ 2028800 / 7 * (w : ℝ) ^ 5 + 10786624 / 441 * (w : ℝ) ^ 4 +
        2080112 / 3087 * (w : ℝ) ^ 3 + 64 / 9 * (w : ℝ) ^ 2 := by positivity
  linarith

end Erdos573Pencil
