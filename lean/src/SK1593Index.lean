import SK1590Law
import EnergyOperator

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


open Global366.GainLink.Packet
open scoped BigOperators
set_option maxHeartbeats 450000
set_option maxRecDepth 6000
omit [IsGalois ℚ E]
variable (T : Type)

def old1593 : Coord n S → Coord n (S ⊕ T) :=
  Sum.elim Sum.inl (fun s => .inr (.inl s))

omit [Fintype S] in
theorem oldInjective1593 : Function.Injective (old1593 (n:=n) (S:=S) T) := by
  rintro (i|s) (j|t) <;> simp [old1593]

omit [Fintype S] in
theorem parts1593 (i : Coord n (S ⊕ T)) :
    (∃ j, i = old1593 T j) ∨ ∃ t, i = .inr (.inr t) := by
  rcases i with i|(s|t)
  · exact .inl ⟨.inl i,rfl⟩
  · exact .inl ⟨.inr s,rfl⟩
  · exact .inr ⟨t,rfl⟩

def lift1593 : (Coord n S → E) →ₗ[E] (Coord n (S ⊕ T) → E) where
  toFun f := Sum.elim (fun i => f (.inl i)) (Sum.elim (fun s => f (.inr s)) (fun _ => 0))
  map_add' f g := by
    funext i
    rcases i with i|(s|t)
    · rfl
    · rfl
    · exact (add_zero (0:E)).symm
  map_smul' a f := by
    funext i
    rcases i with i|(s|t)
    · rfl
    · rfl
    · exact (smul_zero a : a • (0:E) = 0).symm

omit [Fintype S] [NumberField E] in
theorem liftOld1593 (u : Coord n S → E) (i : Coord n S) :
    lift1593 T u (old1593 T i) = u i := by
  cases i <;> rfl

omit [Fintype S] [NumberField E] in
theorem liftInjective1593 :
    Function.Injective (lift1593 (S:=S) (n:=n) (E:=E) T) := by
  intro f g h
  funext i
  exact (liftOld1593 T f i).symm.trans ((congrFun h (old1593 T i)).trans (liftOld1593 T g i))

def final1593 (f : Coord n S → Coord n S → E) :
    Coord n (S ⊕ T) → Coord n (S ⊕ T) → E :=
  Sum.elim (fun i => lift1593 T (f (.inl i))) (Sum.elim
    (fun s => lift1593 T (f (.inr s))) (fun _ => 0))

omit [Fintype S] [NumberField E] in
theorem finalOld1593 (f : Coord n S → Coord n S → E) (i : Coord n S) :
    final1593 T f (old1593 T i) = lift1593 T (f i) := by
  cases i <;> rfl

def scalar1593 : S ⊕ T → Profile (Aut E) := Sum.elim d.scalar (fun _ => 0)

theorem orderOld1593 (g : Aut E) (u : ℝ) (i : Coord n S) :
    finalOrders (scalar1593 d T) n g u (old1593 T i) = finalOrders d.scalar n g u i := by
  cases i <;> rfl

def included1593 (g : Aut E) (u : ℝ) (b : ℕ) (hb : 0 < b) :
    {i // b ≤ finalOrders d.scalar n g u i} ≃
      {j // b ≤ finalOrders (scalar1593 d T) n g u j} := by
  let f : {i // b ≤ finalOrders d.scalar n g u i} →
      {j // b ≤ finalOrders (scalar1593 d T) n g u j} :=
    fun i => ⟨old1593 T i.val,by rw [orderOld1593];exact i.property⟩
  apply Equiv.ofBijective f
  constructor
  · exact fun _ _ h => Subtype.ext (oldInjective1593 T (congrArg Subtype.val h))
  · rintro ⟨j,hj⟩
    rcases parts1593 T j with ⟨i,rfl⟩|⟨t,rfl⟩
    · rw [orderOld1593] at hj
      exact ⟨⟨i,hj⟩,Subtype.ext rfl⟩
    · exact (hb.not_ge (show b ≤ 0 from hj)).elim

theorem same1593 (g : Aut E) (u : ℝ) (b : ℕ) (hb : 0 < b)
    (j : {j // b ≤ finalOrders (scalar1593 d T) n g u j}) :
    old1593 T ((included1593 d T g u b hb).symm j).val = j.val :=
  congrArg Subtype.val ((included1593 d T g u b hb).apply_symm_apply j)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.old1593
#print axioms Erdos366.Skeleton.Neutral.oldInjective1593
#print axioms Erdos366.Skeleton.Neutral.parts1593
#print axioms Erdos366.Skeleton.Neutral.lift1593
#print axioms Erdos366.Skeleton.Neutral.liftOld1593
#print axioms Erdos366.Skeleton.Neutral.liftInjective1593
#print axioms Erdos366.Skeleton.Neutral.final1593
#print axioms Erdos366.Skeleton.Neutral.finalOld1593
#print axioms Erdos366.Skeleton.Neutral.scalar1593
#print axioms Erdos366.Skeleton.Neutral.orderOld1593
#print axioms Erdos366.Skeleton.Neutral.included1593
#print axioms Erdos366.Skeleton.Neutral.same1593
