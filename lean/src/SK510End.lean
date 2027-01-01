import SK509End
import SK508End
import SK492End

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


open Gauss PowerPrice OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
open scoped BigOperators
attribute [local instance] Cone.costs
variable {K X : Type} [Field K] [NumberField K] [IsGalois ℚ K] {A : Env X}
  [Fintype X] [Nonempty X]
  (P : WindowPrice.Mux K A Unit (Fin 2) 1) (d : PairData181)
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω
local notation "S₀" => system196 d ι₀ (embedding196 K)
open scoped ComplexConjugate
open WindowPrice

open Erdos366.PacketCosts WindowPrice.Pool Mean
set_option maxHeartbeats 1600000

open Finset

theorem fade510 {a S G g κ w v t : ℝ}
    (h : ∀ α : ℝ, a ≤ κ*(g*(S*G+t+(w+v)*Real.exp (-2*α)/2))) :
    a ≤ g*S*(κ*G) + g*(κ*t) := by
  by_contra! ha
  obtain ⟨α,hα⟩ := fade259 (g*κ) (w+v) (sub_pos.mpr ha)
  linarith only [h α,hα]

theorem paired510 (Z : Gauss.Zoom S₀) (v₀ : FinPlace K)
    (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ)
    (hp : ∀ s, (P.win (partner431 s)).cut.I ≤ (P.win s).cut.J)
    (hd : ∀ s, (P.win s).d = 1)
    (b : InfinitePlace K → Prop)
    (hc : ∀ φ : K →+* ℂ, b (InfinitePlace.mk φ) → ∀ x, φ ((P.win 1).x x : K) = conj (φ ((P.win 0).x x : K)))
    (hr : Sensor.ratio (P.base 1) = Sensor.ratio (P.base 0))
    (y : ℝ) (hy : 1 ≤ y) (hcap : ∀ i, moment508 P i ≤ y ^ 2)
    (hw : Z.WindowProtocol) (sys : WindowPrice.System K)
    (hrep : Represents sys (Z.coldLab v₀)) (hwarm : sys.W = (realFrame Z v₀).W)
    (T : Test K A) (ht : P.Match181 T) :
    ∑ v ∈ V, v.place.weight * (sys.C.cost T - (sys.W v κ).cost T) ≤
      κ * (𝔼 φ : K →+* ℂ, goal509 (b (InfinitePlace.mk φ)) (P.weight 0) (P.weight 1)
        (Sensor.ratio (P.base 0)) y) := by
  let G := 𝔼 φ : K →+* ℂ, goal509 (b (InfinitePlace.mk φ)) (P.weight 0) (P.weight 1)
    (Sensor.ratio (P.base 0)) y
  have main := endpoint389 Z v₀ T T V hk sys hrep hwarm (c:=κ*G)
    (Sensor.ratio_pos (P.base 0)) (P.base 0) (P.base 0) (P.weight 0) (P.weight 1) κ
  rw [sub_self,zero_add] at main
  refine main (Filter.Eventually.frequently (Filter.Eventually.of_forall ?_))
  intro N g
  let r := Sensor.ratio (P.base 0)
  let S := ∑ j : Fin (N+1), r^j.val
  have hs : (∑ i, (g*factors388 (Sensor.ratio_pos (P.base 0)) N i).val) = g.val * S := by
    rw [show S = ∑ j : Fin (N+1), r^j.val from rfl,Finset.mul_sum]
    rfl
  rw [hs]
  refine fade510 (w:=P.weight 0) (v:=P.weight 1) fun α => ?_
  change (∑ j, (zoom491 P g N j).val * gap389 Z v₀ T T V hk (zoom491 P g N j)) ≤ _
  rw [gaps492 Z v₀ P hw ht g N hr V hk]
  have he := mixed508 (diagonal491 P g N) d (fun _ => y) Z v₀ V hk α hp
    (fun _ => lt_add_one _) hd (fun _ => rfl) b hc (fun _ => hy) (fun i _ => hcap i)
  refine he.trans_eq ?_
  simp only [diagonal509 P _ hr,← mul_expect,expect_add_distrib,Fintype.expect_const]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.fade510
#print axioms Erdos366.Skeleton.Neutral.paired510
