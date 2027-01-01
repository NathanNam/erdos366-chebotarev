import SK1255End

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


open Finset WindowPrice Asymptotic ScaledModel Real LocalModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose Test1162.fx Test1162.nx Page1181.fx Page1181.nx
set_option maxHeartbeats 11500000
set_option maxRecDepth 68000
variable {K F : Type} [Field K] [NumberField K] [Field F] [CharZero F] [IsAlgClosed F]
    {v : FinPlace K} {κ : ℝ} {n : ℕ} {A : Fin n → Test1162 K}
    {φ : InfinitePlace K → (K →+* ℂ)} (Q : Partition1162 A φ)
    {a : ℝ} (pp : ∀ i, Page1181 (A i) a)
    (P₀ : Finset Nat.Primes) (M : ScaledModel v κ) (ι₀ : F →+* M.B)

abbrev slot1256 (i : Ordinary1178 Q) := (A i.val.1).X
abbrev signal1256 (i : Ordinary1178 Q) := env1162 (A i.val.1)
abbrev given1256 (i : Ordinary1178 Q) : Win K (signal1256 Q i) := (A i.val.1).w i.val.2
def oldTop1256 (i : Ordinary1178 Q) := (A i.val.1).h i.val.2
def shifts1256 (A : Fin n → Test1162 K) (a S c : ℝ) (u : Fin n) := a - (c + ((A u).level:ℝ)*S)
def readOff1256 (i : Ordinary1178 Q) (_ : M.ι) (x : sample1254 pp) :=
  (pp i.val.1).pr (x i.val.1)

theorem locations1256 (S c : ℝ)
    {D : M.ι → Type} [∀ k, Finite (D k)] [∀ k, Nonempty (D k)]
    {Γ : ProbeCalculus.Internal.Ctx M.series D}
    {p : ∀ k, D k → sample1254 pp}
    (hp : (sheets1254 pp M (shifts1256 A a S c)).Ext Γ p)
    (hc : ∀ u, c + ((A u).level : ℝ)*S ≤ a) :
    Γ.Assigns (fun _ => pageEnv1195 pp) p ∧
    (∀ i, ∀ᶠ k in M.U, (pageEnv1195 pp).Local (signal1256 Q i) (readOff1256 Q pp M i k)) ∧
    ∀ i : Ordinary1178 Q, Γ.At (fun _ => up (shifts1256 A a S c i.val.1))
      (fun k z => readOff1256 Q pp M i k (p k z)) := by
  refine ⟨(assigned1254 pp M _ (fun i => sub_nonneg.mpr (hc i))).ext hp,?_,?_⟩
  · exact fun i => .of_forall fun _ _ _ _ h => (pp i.val.1).localMap (h i.val.1)
  exact fun i => ((sheetAt1254 pp M (shifts1256 A a S c) i.val.1).map
    (fun _ => (pp i.val.1).pr)).ext hp


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.slot1256
#print axioms Erdos366.Skeleton.Neutral.signal1256
#print axioms Erdos366.Skeleton.Neutral.given1256
#print axioms Erdos366.Skeleton.Neutral.oldTop1256
#print axioms Erdos366.Skeleton.Neutral.shifts1256
#print axioms Erdos366.Skeleton.Neutral.readOff1256
#print axioms Erdos366.Skeleton.Neutral.locations1256
