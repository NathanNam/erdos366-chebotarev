import SK359End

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
open Global366.SlotEnergy.Component
open Finset
set_option maxHeartbeats 1400000
variable (U : S → S → Prop) (w : S → S → ℕ)
  {q : P → Profile (Aut E)} {f : S → Profile (Aut E)} (F : Global366.SlotEnergy.Component.Plan x y n q f)
  (g : Aut E) (u : ℝ) (hu : 0 < u) (b : ℕ) (hb : 0 < b)

omit [IsGalois ℚ E] [NumberField E] in
theorem empty363 {I J V : Type} [Fintype J] [AddCommGroup V] [Module E V]
    (old : I → V) (e : J ≃ I) (r : J → V →ₗ[E] E) [IsEmpty J] :
    genericDet old e r = 1 := Matrix.det_isEmpty

include hu hb in
omit [IsGalois ℚ E] in
theorem nonzero363 (B : P → Coord n S → E) (o : Coord n S → ℕ)
    (h : ∀ (τ : E →ₐ[ℚ] ℂ) a, a < univ.sup (fun i => q i g u) →
      ∀ (e : Pairing (fun i => q i g u) (finalOrders f n g u) (a+1))
        (d : Pairing (fun i => q i g u) o (a+1)),
      ‖τ (rawDet F.old x y F.c F.d g _ _ _ e)‖ ≤
        ‖τ (rawDet B x y F.c F.d g _ _ _ d)‖)
    (d : Pairing (fun i => q i g u) o b) :
    rawDet B x y F.c F.d g _ _ _ d ≠ 0 := by
  obtain _|a := b
  · exact (Nat.lt_irrefl _ hb).elim
  by_cases hi : a < univ.sup (fun i => q i g u)
  · let τ : E →ₐ[ℚ] ℂ := IsAlgClosed.lift
    let e := (F.rows.basis g u hu (a+1) hb).reindex
    have hn : rawDet F.old x y F.c F.d g _ _ _ e ≠ 0 := (at_cut F.form g u hu _ hb e).1
    have hh := h τ a hi e d
    intro hz
    rw [hz,map_zero,norm_zero] at hh
    exact (norm_pos_iff.mpr ((map_ne_zero τ).mpr hn)).not_ge hh
  have : IsEmpty {i // a+1 ≤ o i} := ⟨fun i =>
    hi ((d i).property.trans (le_sup (f:=fun j => q j g u) (mem_univ (d i).val)))⟩
  have hz : rawDet B x y F.c F.d g _ _ _ d = 1 :=
    empty363 (atLevel (fun i => q i g u) B (a+1)) d (fun j => readAt x y F.c F.d g j.val)
  exact hz.trans_ne one_ne_zero


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.empty363
#print axioms Erdos366.Skeleton.Neutral.nonzero363
