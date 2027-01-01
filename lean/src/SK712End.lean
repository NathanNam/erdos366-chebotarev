import SK709End
import SK674End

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


open Matrix Erdos366.Chain MvPolynomial
variable {I D L R : Type} [Field L] [CommRing R] [DecidableEq D] [Fintype D]
    (f : R →+* L) (z : I → L) (t : L)
    (a d : ℕ → D → L) (s : D → L)
    (ps : Program I D R) {m : ℕ} (hl : ps.length = m)
set_option maxHeartbeats 9500000
set_option maxRecDepth 19000

def source712 (u : (D → I) × Triple D (MvPolynomial I R)) (x y : D → L) :=
  x + (feed709 f z t u.2.P *ᵥ x + feed709 f z t u.2.Q *ᵥ y)

theorem move712 (u : (D → I) × Triple D (MvPolynomial I R)) (x y : D → L) :
    act (u.2.map (eval₂ f z)) (z ∘ u.1) t s x y =
      source712 f z t u x y + pass695 f z t u.1 u.2 *ᵥ s := by
  simp only [act,Triple.map,source712,feed709,pass695,add_mulVec,smul_mulVec,smul_add]
  abel

local notation "S₀" => suffix674 f z t a d s ps
local notation "u₀" => part709 ps hl

theorem exact712 (j : Fin m) :
    S₀ j.val = source712 f z t (u₀ j) (a j.rev.val) (d j.rev.val) +
      pass695 f z t (u₀ j).1 (u₀ j).2 *ᵥ S₀ (j.val+1) := by
  have hj : j.val < ps.length := by rw [hl]; exact j.isLt
  have hs : (ps.drop (j.val+1)).length = j.rev.val := by
    rw [List.length_drop,hl,Fin.val_rev]
  rw [suffix674,List.drop_eq_getElem_cons hj,Erdos366.Chain.output,hs]
  exact move712 f z t (S₀ (j.val+1)) (u₀ j) _ _

variable (W : Fin (m+1) → Matrix D D L) (q : Fin m → D → L)

def packet712 (j : Fin (m+1)) : D → L :=
  Fin.lastCases (motive:=fun _ => D → L) (W (Fin.last m) *ᵥ s)
    (fun k => W k.castSucc *ᵥ source712 f z t (u₀ k) (a k.rev.val) (d k.rev.val)) j

theorem transfer712 (j : Fin m)
    (h : W j.castSucc * pass695 f z t (u₀ j).1 (u₀ j).2 = diagonal (q j) * W j.succ) :
    W j.castSucc *ᵥ S₀ j.val =
      packet712 f z t a d s ps hl W j.castSucc +
        diagonal (q j) *ᵥ (W j.succ *ᵥ S₀ (j.val+1)) := by
  rw [exact712 f z t a d s ps hl j,mulVec_add,mulVec_mulVec,h,packet712,
    Fin.lastCases_castSucc,mulVec_mulVec]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.source712
#print axioms Erdos366.Skeleton.Neutral.move712
#print axioms Erdos366.Skeleton.Neutral.exact712
#print axioms Erdos366.Skeleton.Neutral.packet712
#print axioms Erdos366.Skeleton.Neutral.transfer712
