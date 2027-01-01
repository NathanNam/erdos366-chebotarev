import SK390End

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


open WindowPrice Sensor WindowPrice.Mux
set_option maxHeartbeats 780000
variable {K X : Type} [Field K] {A : Env X}
  (P : Mux K A Unit (Fin 2) 1) (g : Factor) (n : ℕ)

def zoom491 (j : Fin (n+1)) : Factor :=
  g * factors388 (ratio_pos (P.base 0)) n j

def diagonal491 : Mux K A (Fin (n+1)) (Fin 2) (n+1) where
  off j := (↑(n+1) : ℝ) + 1 - j.val
  off_pos j := by
    have h : (j.val:ℝ) < ↑(n+1) := by exact_mod_cast j.isLt
    linarith
  tap j := (P.stretch (zoom491 P g n j)).tap ()
  win := P.win
  base := (P.stretch g).base
  start _ := (↑(n+1) : ℝ) + 1
  start_gt _ := lt_add_one _
  page _ j := j
  page_off _ _ := rfl
  top i j := (P.stretch (zoom491 P g n j)).top i 0

theorem price491 (i) : (diagonal491 P g n).weight i = P.weight i * g.val := by
  change (P.stretch g).weight i = _
  simp [stretch]

theorem ratio491 (i) : ratio ((diagonal491 P g n).base i) = ratio (P.base i) := by
  simp [diagonal491,stretch]

variable (hr : ratio (P.base 1) = ratio (P.base 0))
include hr

theorem band491 (i) (j : Fin (n+1)) :
    (diagonal491 P g n).band i j = (P.stretch (zoom491 P g n j)).base i := by
  have h : ratio (P.base i) = ratio (P.base 0) := by fin_cases i <;> first | rfl | exact hr
  ext <;> simp [band,bandAt,diagonal491,stretch,zoom491,factors388,h,mul_assoc]

theorem cost491 [NumberField K] [Finite X] [Nonempty X] {v : FinPlace K} {κ}
    (L : ScaledModel v κ) (δ : Fin 2 → ℝ) :
    (diagonal491 P g n).cost L δ =
      ∑ j : Fin (n+1), (P.stretch (zoom491 P g n j)).cost L δ := by
  have hslot (i : Fin 2) (j : Fin (n+1)) :
      (diagonal491 P g n).slot L δ i j =
      ((P.stretch (zoom491 P g n j)).win i).read L ((P.stretch (zoom491 P g n j)).base i)
        ((P.stretch (zoom491 P g n j)).top i 0)
        (δ i + ((P.stretch (zoom491 P g n j)).win i).slope v κ) := by
    rw [Mux.slot,band491 P g n hr]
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
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.zoom491
#print axioms Erdos366.Skeleton.Neutral.diagonal491
#print axioms Erdos366.Skeleton.Neutral.price491
#print axioms Erdos366.Skeleton.Neutral.ratio491
#print axioms Erdos366.Skeleton.Neutral.band491
#print axioms Erdos366.Skeleton.Neutral.cost491
