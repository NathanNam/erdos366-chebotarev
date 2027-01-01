import SK491End
import SK181AuxPool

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


open Erdos366.PacketCosts
open WindowPrice WindowPrice.Pool Mean
variable {K : Type} [Field K] [NumberField K]
    {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    {e : K →+* F} {S₀ : Gauss.System e} (Z : Gauss.Zoom S₀) (v₀ : FinPlace K)
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (P : Mux K A Unit (Fin 2) 1) {T : Test K A}
    (hw : Z.WindowProtocol) (ht : P.Match181 T)
    (g : Factor) (n : ℕ) (hr : Sensor.ratio (P.base 1) = Sensor.ratio (P.base 0))

include hw ht hr

theorem cold492 :
    (diagonal491 P g n).cost (Z.coldLab v₀) 0 =
      ∑ j : Fin (n+1), (zoom491 P g n j).val *
        (frozen Z v₀ (zoom491 P g n j)).testPrice.cost T := by
  refine (cost491 P g n hr _ 0).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [stretch _ _ _ hw,ht.cost₀]

theorem warm492 (v : FinPlace K) {κ : ℝ} (hk : 0 < κ) :
    Z.mean v κ (fun z => (diagonal491 P g n).cost (Z.thermalLab hk z) 0) =
      ∑ j : Fin (n+1), (zoom491 P g n j).val *
        (thermal Z v hk (zoom491 P g n j)).cost T := by
  have eq (z : Z.Z v κ) :
      (diagonal491 P g n).cost (Z.thermalLab hk z) 0 =
        ∑ j : Fin (n+1), (zoom491 P g n j).val *
          (scaledWarm Z v hk (zoom491 P g n j) z).testPrice.cost T := by
    refine (cost491 P g n hr _ 0).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [stretch_v _ _ hw,ht.cost₀]
  simp only [eq,Mean.sum,Mean.mul]
  rfl

theorem gaps492 (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ) :
    (∑ j : Fin (n+1), (zoom491 P g n j).val *
      gap389 Z v₀ T T V hk (zoom491 P g n j)) =
    ∑ v ∈ V, v.place.weight * ((diagonal491 P g n).cost (Z.coldLab v₀) 0 -
      Z.mean v κ (fun z => (diagonal491 P g n).cost (Z.thermalLab hk z) 0)) := by
  simp only [gap389,sub_self,sub_zero,cold492 Z v₀ P hw ht g n hr,
    warm492 Z P hw ht g n hr,← Finset.sum_sub_distrib,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cold492
#print axioms Erdos366.Skeleton.Neutral.warm492
#print axioms Erdos366.Skeleton.Neutral.gaps492
