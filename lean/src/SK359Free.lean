import SK356End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Station Finset
set_option maxHeartbeats 3900000
variable {M k r j Z : ℕ} {I J : Type} {X u v : ℝ} (T : Slots E M) (g : Aut E)


omit [IsGalois ℚ E] [NumberField E] in
theorem free359 {V : Type} [AddCommGroup V] [Module E V] [Fintype J]
    (old : I → V) (e : J ≃ I) (r : J → V →ₗ[E] E) (h : genericDet old e r ≠ 0) :
    LinearIndependent E old := by
  have h₁ : LinearIndependent E (minor old e r).row := by
    unfold genericDet at h
    exact Matrix.linearIndependent_rows_of_det_ne_zero h
  have h₂ : LinearIndependent E (old ∘ e) :=
    LinearIndependent.of_comp (LinearMap.pi r) h₁
  exact (linearIndependent_equiv e).mp h₂

omit [IsGalois ℚ E] [Fintype P] in
theorem readFree359 (B : P → Coord n S → E) (q : P → ℕ)
    (o : Coord n S → ℕ) (x y c z : E) (b : ℕ) (e : Pairing q o b)
    (h : rawDet B x y c z g q o b e ≠ 0) :
    LinearIndependent E (atLevel q B b) :=
  free359 (atLevel q B b) e (fun j => readAt x y c z g j.val) h

variable {q : P → Prof E} {f : S → Prof E}

omit [IsGalois ℚ E] in
theorem compare359 (F : Plan x y n q f) (B : P → Coord n S → E) (f' : S → Prof E)
    (e' : ∀ g u, 0 < u → ∀ b, 0 < b →
      Pairing (fun i => q i g u) (finalOrders f' n g u) b)
    (h : ∀ g (τ : E →ₐ[ℚ] ℂ) u, 0 < u → ∀ b < univ.sup (fun i => q i g u),
      ∀ (a : Pairing (fun i => q i g u) (finalOrders f n g u) (b+1))
        (a' : Pairing (fun i => q i g u) (finalOrders f' n g u) (b+1)),
      ‖τ (rawDet F.old x y F.c F.d g _ _ _ a)‖ ≤
        ‖τ (rawDet B x y F.c F.d g _ _ _ a')‖) :
    ∀ g u, 0 < u → ∀ b, 0 < b →
      LinearIndependent E (atLevel (fun i => q i g u) B b) := by
  intro p u hu b hb
  obtain _|b := b
  · exact (Nat.lt_irrefl _ hb).elim
  by_cases hi : b < univ.sup (fun i => q i p u)
  · let τ : E →ₐ[ℚ] ℂ := IsAlgClosed.lift
    let e := (F.rows.basis p u hu (b+1) hb).reindex
    have hn : rawDet F.old x y F.c F.d p _ _ _ e ≠ 0 := (at_cut F.form p u hu _ hb e).1
    have hh := h p τ u hu b hi e (e' p u hu _ hb)
    refine readFree359 p B _ _ x y F.c F.d _ (e' p u hu _ hb) ?_
    intro hz
    rw [hz,map_zero,norm_zero] at hh
    exact (norm_pos_iff.mpr ((map_ne_zero τ).mpr hn)).not_ge hh
  have : IsEmpty {i : P // b+1 ≤ q i p u} := ⟨fun i =>
    hi (i.property.trans (le_sup (f:=fun j => q j p u) (mem_univ i.val)))⟩
  exact linearIndependent_empty_type


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.free359
#print axioms Erdos366.Skeleton.Neutral.readFree359
#print axioms Erdos366.Skeleton.Neutral.compare359
