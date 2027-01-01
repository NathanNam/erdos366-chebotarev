import Y19Pair
import X19LiteralEnd

namespace Erdos366.Bands
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost

open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Diagonal Erdos366.Sep

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
    {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]

theorem copies_join (r : Type) [Fintype r] (P Q : BProbe L I X) :
    copies r (P ⊔ Q) = copies r P ⊔ copies r Q := by
  refine BProbe.eq_semantic fun Ω y _ => ?_
  rw [BProbe.raw_sup,World.has_sup]
  change Ω.Has (Probe.pi (fun _ : r => (P ⊔ Q).raw)) y ↔
    Ω.Has (Probe.pi (fun _ : r => P.raw)) y ∧ Ω.Has (Probe.pi (fun _ : r => Q.raw)) y
  rw [World.has_pi,World.has_pi,World.has_pi]
  simp only [BProbe.raw_sup,World.has_sup,forall_and]

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (Z : ScaledModel v κ) (E : Type) [Field E] [NumberField E] {n : ℕ}

theorem multi_join (P Q : BProbe Z.series I (T Z n)) :
    multi Z E (P ⊔ Q) = multi Z E P ⊔ multi Z E Q := by
  refine BProbe.eq_semantic fun Ω y hy => ?_
  rw [BProbe.raw_sup,World.has_sup,has_multi,has_multi,has_multi]
  simp only [hy,true_and,BProbe.raw_sup,World.has_sup,forall_and]

theorem multi_size (P : BProbe Z.series I (T Z n)) :
    (multi Z E P).cap = Fintype.card (Over.Ix E) • P.cap := by
  apply BProbe.scale_inj Z.U I
  rw [map_nsmul,BProbe.scale_cap,BProbe.scale_cap]
  have h := tensor_measure Z E P
  rw [Probe.cap_zero,Probe.cap_zero] at h
  exact h

end
end Erdos366.Bands
