import SK995End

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


open Finset Real
variable (P : Finset Nat.Primes) (b : ℝ)
set_option maxHeartbeats 6900000
set_option maxRecDepth 35000

abbrev letters996 := ∀ p : P, Fin (Seed.q p.val (index995 p.val b))

theorem card996 :
    Nat.card (letters996 P b) = ∏ p : P, size995 p.val b := by
  unfold letters996
  rw [Nat.card_pi]
  simp only [Nat.card_fin,size995]

variable (A : Type) [Field A] [CharZero A] [IsAlgClosed A]

def symbol996 (z : letters996 P b) : A := ∏ p : P, Seed.slot A (z p)

theorem slot996 (p : Nat.Primes) :
    let k := index995 p b
    (∃ u v : Fin (Seed.q p k), u ≠ v ∧ Seed.slot A u = 1 ∧ Seed.slot A v = 1) ∧
    ∀ x y : Fin (Seed.q p k),
      Seed.slot A x = Seed.slot A y ↔ x.val - 1 = y.val - 1 := by
  intro k
  have hq := Seed.one_lt_q p k
  constructor
  · exact ⟨⟨0,zero_lt_one.trans hq⟩,⟨1,hq⟩,fun e => Nat.zero_ne_one (congrArg Fin.val e),
      pow_zero _,pow_zero _⟩
  intro x y
  unfold Seed.slot
  have hx := x.isLt
  have hy := y.isLt
  exact ⟨(Seed.root_isPrimitiveRoot A p k).pow_inj (by omega) (by omega),
    fun e => by rw [e]⟩

theorem duplicate996 (hp : P.Nonempty) :
    ∃ x y : letters996 P b, x ≠ y ∧ symbol996 P b A x = 1 ∧ symbol996 P b A y = 1 := by
  let x : letters996 P b := fun p => ⟨0,zero_lt_one.trans (Seed.one_lt_q ..)⟩
  let y : letters996 P b := fun p => ⟨1,Seed.one_lt_q ..⟩
  refine ⟨x,y,?_,?_,?_⟩
  · obtain ⟨p,hp⟩ := hp
    exact fun e => Nat.zero_ne_one (congrArg Fin.val (congrFun e ⟨p,hp⟩))
  · exact prod_eq_one fun _ _ => pow_zero _
  exact prod_eq_one fun _ _ => pow_zero _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.letters996
#print axioms Erdos366.Skeleton.Neutral.card996
#print axioms Erdos366.Skeleton.Neutral.symbol996
#print axioms Erdos366.Skeleton.Neutral.slot996
#print axioms Erdos366.Skeleton.Neutral.duplicate996
