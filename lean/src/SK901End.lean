import SK389End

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


open Erdos366.PacketCosts WindowPrice WindowPrice.Pool Finset Sensor
variable {D : Type} [Fintype D]
set_option maxHeartbeats 4100000
set_option maxRecDepth 24000

def degree901 (x : D → ℕ) := ∑ i, x i
abbrev Simplex901 (D : Type) [Fintype D] (n : ℕ) := {x : D → ℕ // degree901 x ≤ n}
abbrev Shell901 (D : Type) [Fintype D] (n : ℕ) := {x : D → ℕ // degree901 x = n}

def box901 {n : ℕ} (x : Simplex901 D n) (i : D) : Fin (n+1) :=
  ⟨x.val i,Nat.lt_succ_of_le ((single_le_sum (f:=x.val) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans x.property)⟩

theorem injective901 (n : ℕ) : Function.Injective (box901 (D:=D) (n:=n)) := by
  intro x y he
  exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun he i))

def include901 {n : ℕ} (x : Shell901 D n) : Simplex901 D n := ⟨x.val,x.property.le⟩

theorem shellInj901 (n : ℕ) : Function.Injective (include901 (D:=D) (n:=n)) :=
  fun _ _ e => Subtype.ext (congrArg (fun y : Simplex901 D n => y.val) e)

instance simplexFinite901 (D : Type) [Fintype D] (n : ℕ) : Fintype (Simplex901 D n) :=
  Fintype.ofInjective _ (injective901 n)

instance shellFinite901 (D : Type) [Fintype D] (n : ℕ) : Fintype (Shell901 D n) :=
  Fintype.ofInjective _ (shellInj901 n)

def scale901 (I : D → Band) (x : D → ℕ) : Factor :=
  ⟨∏ i, ratio (I i) ^ x i,prod_pos fun i _ => pow_pos (ratio_pos (I i)) (x i)⟩

def shellMass901 (I : D → Band) (n : ℕ) :=
  ∑ x : Shell901 D n, (scale901 I x.val).val

theorem size901 (n : ℕ) : Fintype.card (Shell901 D n) ≤ (n+1)^Fintype.card D := by
  simpa only [Fintype.card_fun,Fintype.card_fin] using
    Fintype.card_le_of_injective _ ((injective901 (D:=D) n).comp (shellInj901 n))

theorem root901 (I : D → Band) (n : ℕ) (g : Factor) :
    g.val ≤ ∑ x : Simplex901 D n, (g * scale901 I x.val).val := by
  let z : Simplex901 D n := ⟨fun _ => 0,by simp [degree901]⟩
  have h := single_le_sum (s:=univ)
    (f:=fun x : Simplex901 D n => (g * scale901 I x.val).val)
    (fun x _ => (g * scale901 I x.val).property.le) (mem_univ z)
  have he : (g * scale901 I z.val).val = g.val := by
    change g.val * (∏ i, ratio (I i) ^ (0:ℕ)) = _
    simp
  exact he.ge.trans h

#print axioms Erdos366.Skeleton.Neutral.simplexFinite901
#print axioms Erdos366.Skeleton.Neutral.shellFinite901

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.degree901
#print axioms Erdos366.Skeleton.Neutral.Simplex901
#print axioms Erdos366.Skeleton.Neutral.Shell901
#print axioms Erdos366.Skeleton.Neutral.box901
#print axioms Erdos366.Skeleton.Neutral.injective901
#print axioms Erdos366.Skeleton.Neutral.include901
#print axioms Erdos366.Skeleton.Neutral.shellInj901
#print axioms Erdos366.Skeleton.Neutral.scale901
#print axioms Erdos366.Skeleton.Neutral.shellMass901
#print axioms Erdos366.Skeleton.Neutral.size901
#print axioms Erdos366.Skeleton.Neutral.root901
