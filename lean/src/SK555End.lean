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


section
open WindowPrice Sensor WindowPrice.Mux
set_option maxHeartbeats 780000
variable {K X D : Type} [Field K] {A : Env X}
  (P : Mux K A Unit D 1) (a : D) (g : Factor) (n : ℕ)

def zoom555 (j : Fin (n+1)) : Factor :=
  g * factors388 (ratio_pos (P.base a)) n j

def diagonal555 : Mux K A (Fin (n+1)) D (n+1) where
  off j := (↑(n+1) : ℝ) + 1 - j.val
  off_pos j := by
    have h : (j.val:ℝ) < ↑(n+1) := by exact_mod_cast j.isLt
    linarith
  tap j := (P.stretch (zoom555 P a g n j)).tap ()
  win := P.win
  base := (P.stretch g).base
  start _ := (↑(n+1) : ℝ) + 1
  start_gt _ := lt_add_one _
  page _ j := j
  page_off _ _ := rfl
  top i j := (P.stretch (zoom555 P a g n j)).top i 0

theorem price555 (i) : (diagonal555 P a g n).weight i = P.weight i * g.val := by
  change (P.stretch g).weight i = _
  simp [stretch]

theorem ratio555 (i) : ratio ((diagonal555 P a g n).base i) = ratio (P.base i) := by
  simp [diagonal555,stretch]

variable (hr : ∀ i, ratio (P.base i) = ratio (P.base a))
include hr

theorem band555 (i) (j : Fin (n+1)) :
    (diagonal555 P a g n).band i j = (P.stretch (zoom555 P a g n j)).base i := by
  have h : ratio (P.base i) = ratio (P.base a) := hr i
  ext <;> simp [band,bandAt,diagonal555,stretch,zoom555,factors388,h,mul_assoc]

theorem cost555 [Fintype D] [NumberField K] [Finite X] [Nonempty X] {v : FinPlace K} {κ}
    (L : ScaledModel v κ) (δ : D → ℝ) :
    (diagonal555 P a g n).cost L δ =
      ∑ j : Fin (n+1), (P.stretch (zoom555 P a g n j)).cost L δ := by
  have hslot (i : D) (j : Fin (n+1)) :
      (diagonal555 P a g n).slot L δ i j =
      ((P.stretch (zoom555 P a g n j)).win i).read L ((P.stretch (zoom555 P a g n j)).base i)
        ((P.stretch (zoom555 P a g n j)).top i 0)
        (δ i + ((P.stretch (zoom555 P a g n j)).win i).slope v κ) := by
    rw [Mux.slot,band555 P a g n hr]
    rfl
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [solo_cost]
  refine congrArg (fun R : Read L.series (fun _ => A) => Asymptotic.st R.cost) ?_
  rw [solo_read,Mux.read]
  refine congrArg (_ ⊔ ·) (le_antisymm (Finset.sup_le fun i _ =>
    Finset.sup_le fun j _ => ?_) (Finset.sup_le fun i _ => ?_))
  · split
    · next e =>
        change j = s at e
        subst s
        rw [hslot]
        apply Finset.le_sup_of_le (Finset.mem_univ i)
        exact le_rfl
    · exact bot_le
  · refine Finset.le_sup_of_le (Finset.mem_univ i)
      (Finset.le_sup_of_le (Finset.mem_univ s) ?_)
    rw [ite_eq_left (by rfl),hslot]


end

open Erdos366.PacketCosts
open WindowPrice WindowPrice.Pool Mean
variable {K D : Type} [Fintype D] [Field K] [NumberField K]
    {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    {e : K →+* F} {S₀ : Gauss.System e} (Z : Gauss.Zoom S₀) (v₀ : FinPlace K)
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    (P : Mux K A Unit D 1) {T : Test K A}
    (hw : Z.WindowProtocol) (ht : P.Match181 T)
    (a : D) (g : Factor) (n : ℕ) (hr : ∀ i, Sensor.ratio (P.base i) = Sensor.ratio (P.base a))

include hw ht hr

theorem cold555 :
    (diagonal555 P a g n).cost (Z.coldLab v₀) 0 =
      ∑ j : Fin (n+1), (zoom555 P a g n j).val *
        (frozen Z v₀ (zoom555 P a g n j)).testPrice.cost T := by
  refine (cost555 P a g n hr _ 0).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [stretch _ _ _ hw,ht.cost₀]

theorem warm555 (v : FinPlace K) {κ : ℝ} (hk : 0 < κ) :
    Z.mean v κ (fun z => (diagonal555 P a g n).cost (Z.thermalLab hk z) 0) =
      ∑ j : Fin (n+1), (zoom555 P a g n j).val *
        (thermal Z v hk (zoom555 P a g n j)).cost T := by
  have eq (z : Z.Z v κ) :
      (diagonal555 P a g n).cost (Z.thermalLab hk z) 0 =
        ∑ j : Fin (n+1), (zoom555 P a g n j).val *
          (scaledWarm Z v hk (zoom555 P a g n j) z).testPrice.cost T := by
    refine (cost555 P a g n hr _ 0).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [stretch_v _ _ hw,ht.cost₀]
  simp only [eq,Mean.sum,Mean.mul]
  rfl

theorem gaps555 (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ) :
    (∑ j : Fin (n+1), (zoom555 P a g n j).val *
      gap389 Z v₀ T T V hk (zoom555 P a g n j)) =
    ∑ v ∈ V, v.place.weight * ((diagonal555 P a g n).cost (Z.coldLab v₀) 0 -
      Z.mean v κ (fun z => (diagonal555 P a g n).cost (Z.thermalLab hk z) 0)) := by
  simp only [gap389,sub_self,sub_zero,cold555 Z v₀ P hw ht a g n hr,
    warm555 Z P hw ht a g n hr,← Finset.sum_sub_distrib,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => ?_
  ring


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.zoom555
#print axioms Erdos366.Skeleton.Neutral.diagonal555
#print axioms Erdos366.Skeleton.Neutral.price555
#print axioms Erdos366.Skeleton.Neutral.ratio555
#print axioms Erdos366.Skeleton.Neutral.band555
#print axioms Erdos366.Skeleton.Neutral.cost555
#print axioms Erdos366.Skeleton.Neutral.cold555
#print axioms Erdos366.Skeleton.Neutral.warm555
#print axioms Erdos366.Skeleton.Neutral.gaps555
