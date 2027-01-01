import B3Finite

namespace Erdos366.Prices.Body
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {K X Y Z D : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {W : Finset Plane → ℝ} {I : Type}

variable [Fintype D] {C : Cuts X} {E : Cuts Y} {G : Cuts Z}
    {a : D → X} {S : D → X → K} {T : D → Y → K} {M : X × Y → K}

theorem Selects.lift (C : Cuts X) (E : Cuts Y) (h : Selects a S T M) :
    ∀ᶠ n in atTop, ∃ b : D → C.Box n, Selects b
      (fun d => S d ∘ C.inc n) (fun d => T d ∘ E.inc n) (M ∘ (C.prod E).inc n) := by
  have hc : ∀ᶠ n in atTop, ∀ d, a d ∈ Set.range (C.inc n) :=
    eventually_all.mpr fun d => C.cover (a d)
  filter_upwards [hc] with n hn
  choose b hb using hn
  refine ⟨b, fun d x y => ?_⟩
  change S d (C.inc n x) * M (C.inc n x, E.inc n y) = _
  rw [h, ← hb d, (C.inj n).eq_iff]
  rfl

variable (p : Price W v)

theorem single_pass (h : Selects a S T M) (V : D → Z → K)
    (hm : (C.prod E).Bounded p M) (hb : (C.prod G).Bounded p (single S V)) :
    (E.prod G).value p (single T V) ≤
      (C.prod G).value p (single S V) + (C.prod E).value p M := by
  apply Cuts.value_le
  filter_upwards [h.lift C E] with n hn
  obtain ⟨b,hb'⟩ := hn
  exact (finite_single p (C.lay n) (E.lay n) (G.lay n) hb' (fun d => V d ∘ G.inc n)).trans
    (add_le_add (Cuts.slice_le _ p hb n) (Cuts.slice_le _ p hm n))

theorem words_pass [Fintype I] {m : ℕ} (w : I → Fin m → D) (h : Selects a S T M)
    (V : I → Z → K) (hm : (C.prod E).Bounded p M)
    (hb : ((C.pow m).prod G).Bounded p (words w S V)) :
    ((E.pow m).prod G).value p (words w T V) ≤
      ((C.pow m).prod G).value p (words w S V) + m • (C.prod E).value p M := by
  apply Cuts.value_le
  filter_upwards [h.lift C E] with n hn
  obtain ⟨b,hb'⟩ := hn
  exact (finite_words p (C.lay n) (E.lay n) (G.lay n) w hb' (fun i => V i ∘ G.inc n)).trans
    (add_le_add (Cuts.slice_le _ p hb n) (nsmul_le_nsmul_right (Cuts.slice_le _ p hm n) m))


end
end Erdos366.Prices.Body
