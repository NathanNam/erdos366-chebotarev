import SK468End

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


open scoped BigOperators
open PowerPrice Finset WindowPrice
variable {K X J I : Type} [Field K] {A : Env X} {N : ℕ}
  (P : Mux K A J (Fin 2 × I) N) (k : I) (b : ℝ)

def sub521 : Mux K A J (Fin 2) N where
  off := P.off
  off_pos := P.off_pos
  tap := P.tap
  win i := P.win (i,k)
  base i := P.base (i,k)
  start i := P.start (i,k)
  start_gt i := P.start_gt (i,k)
  page i := P.page (i,k)
  page_off i := P.page_off (i,k)
  top i := P.top (i,k)

def project521 (x : P.Assign b) : (sub521 P k).Assign b :=
  (x.1,fun u => x.2 ⟨(u.1,k),u.2⟩)

theorem onto521 : Function.Surjective (project521 P k b) := by
  let T := fun j => (sub521 P j).Noise → Seed b
  let g : ∀ j, T j := Classical.choice inferInstance
  rintro ⟨x,y⟩
  let f : ∀ j, T j := Function.update g k y
  refine ⟨(x,fun u => f u.1.2 ⟨u.1.1,u.2⟩),?_⟩
  change (x,f k) = (x,y)
  rw [show f k = y from Function.update_self ..]

theorem coeff521 {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    (ι : K →+* F) (live : Bool) (i : Fin 2) (t : (sub521 P k).Term i) (x : P.Assign b) :
    (sub521 P k).coefficient ι live b i t (project521 P k b x) =
      P.coefficient ι live b (i,k) t x := by
  rcases t with ⟨j,_|a⟩ <;> rfl

variable [Fintype I] [Fintype X] [Fintype J]

theorem card521 : Nat.card ((sub521 P k).Assign b) ≤ Nat.card (P.Assign b) :=
  Nat.card_le_card_of_surjective _ (onto521 P k b)

theorem mean521 {F : Type} [Field F] (τ : F →+* ℂ) (ι : K →+* F) (W : I → Frame442 F N) :
    letI := Fintype.ofFinite (P.Assign b)
    (𝔼 x, ∑ j, bound464 (sub521 P j) b τ ι (W j) (project521 P j b x)) =
      ∑ j, mean468 (sub521 P j) τ ι (W j) := by
  let := Fintype.ofFinite (P.Assign b)
  rw [expect_sum_comm]
  exact sum_congr rfl fun j _ =>
    forget468 (V:=P.Noise → Seed b) (labels468 (sub521 P j) τ ι (W j))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.sub521
#print axioms Erdos366.Skeleton.Neutral.project521
#print axioms Erdos366.Skeleton.Neutral.onto521
#print axioms Erdos366.Skeleton.Neutral.coeff521
#print axioms Erdos366.Skeleton.Neutral.card521
#print axioms Erdos366.Skeleton.Neutral.mean521
