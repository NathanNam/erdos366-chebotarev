import SK1141End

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


open Erdos366.Sim Erdos366.Noise
set_option maxHeartbeats 1900000
set_option maxRecDepth 58000
variable {I D B : Type} [Fintype D] [DecidableEq D] {N : ℕ}
    (W : Plan692 I D N)

open Erdos366.Head Erdos366.Change
variable {F : Type} [Field F] (τ : F →+* ℂ) {A : Type}
    (f : A → Fin N → D → F) (w : B → F)

def bare1142 (s : A) (i : D) : Fin (N+1) → F :=
  Fin.lastCases 0 (fun j => f s j i)

def filled1142 (s : A) (v : D → Fin (N+1) → B) (i : D) (j : Fin (N+1)) :=
  bare1142 f s i j + w (v i j)

def rev1142 (s : A) := backward1057 (fun j : Fin N => τ ∘ f s j)

variable [Fintype I]

def physical1142 (z : I → ℂ) (s : A) (v : D → Fin (N+1) → B) :=
  let a := filled1142 f w s v
  score655 (state W.ρ (tail W.p) W.bs W.e W.μ z
    (backward1057 (fun j : Fin N => fun i => τ (a i j.castSucc)))
    (fun i => τ (a i (Fin.last N))))

theorem exact1142 (z : I → ℂ) (s : A) (c : I → B) :
    physical1142 W τ f w z s (page1141 W c) =
      ideal1136 W.ρ W.bs W.e W.e W.p (rev1142 τ f) W.μ
        (nodeKey W.bs W.e) z (τ ∘ w ∘ c) s := by
  have ht : (fun i => τ (filled1142 f w s (page1141 W c) i (Fin.last N))) =
      (τ ∘ w ∘ c) ∘ W.e := by
    funext i
    simp only [filled1142,bare1142,Fin.lastCases_last,zero_add,tail1141,Function.comp_apply]
  unfold physical1142 ideal1136
  dsimp only
  rw [ht]
  apply congrArg score655
  apply state664
  intro j hj
  have h : j < N := by rwa [W.len] at hj
  funext i
  simp only [rev1142,backward1057,dite_eq_left h,filled1142,bare1142,
    Fin.lastCases_castSucc,interior1141,map_add,Pi.add_apply,Function.comp_apply]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bare1142
#print axioms Erdos366.Skeleton.Neutral.filled1142
#print axioms Erdos366.Skeleton.Neutral.rev1142
#print axioms Erdos366.Skeleton.Neutral.physical1142
#print axioms Erdos366.Skeleton.Neutral.exact1142
