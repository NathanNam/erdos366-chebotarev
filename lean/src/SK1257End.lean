import SK1256End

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

variable (S c : ℝ) (δ : ∀ u, Fin (A u).m → ℝ)
def tilt1257 (i : Ordinary1178 Q) := δ i.1.1 i.1.2
def site1257 {a : ℝ} (i : Ordinary1178 Q) := shifts1256 A a S c i.1.1

def ordinaryRequests1257 : Read M.series (fun _ => pageEnv1195 pp) :=
  univ.sup (reads1253 (A₁:=fun _ => pageEnv1195 pp) M (given1256 Q) (band1178 Q)
    (oldTop1256 Q) a (tilt1257 Q δ) (readOff1256 Q pp M) (site1257 Q (a:=a) S c))

def cascades1257 : Read M.series (fun _ => pageEnv1195 pp) :=
  univ.sup fun i => request1192 M (Q.c i) (B:=fun _ => pageEnv1195 pp)
    (project1195 pp M) S c

theorem substitution1257 :
    requests1255 pp M (shifts1256 A a S c) ⊔
      (ordinaryRequests1257 Q pp M S c δ ⊔ cascades1257 Q pp M S c) = all1195 Q pp M S c δ := by
  unfold all1195
  refine congrArg (requests1255 pp M (shifts1256 A a S c) ⊔ ·) ?_
  refine congrArg (· ⊔ cascades1257 Q pp M S c) ?_
  refine Finset.sup_congr rfl fun i _ => ?_
  unfold reads1253 site1257 shifts1256 entry1193
  rw [show oldTop1256 Q i - a + (a - (c + ((A i.val.1).level:ℝ)*S)) =
      oldTop1256 Q i - (c + ((A i.val.1).level:ℝ)*S) by abel]
  rfl

theorem pages1257 (hc : ∀ u, c + ((A u).level : ℝ)*S ≤ a) :
    amount1247 (sheets1254 pp M (shifts1256 A a S c)) (fun _ => id)
      (ordinaryRequests1257 Q pp M S c δ ⊔ cascades1257 Q pp M S c) =
    (all1195 Q pp M S c δ).cost := by
  rw [initial1255 pp M (shifts1256 A a S c) (fun i => sub_nonneg.mpr (hc i)),substitution1257]

theorem charged1257 [M.WindowLaws] (hc : ∀ u, c + ((A u).level : ℝ)*S ≤ a)
    (hd : ∀ u i, Q.r u i = none → δ u i = 0) :
    st (amount1247 (sheets1254 pp M (shifts1256 A a S c)) (fun _ => id)
      (ordinaryRequests1257 Q pp M S c δ ⊔ cascades1257 Q pp M S c)) =
    (∑ i, value1162 M (A i) a (δ i)) + extra1195 pp S c := by
  rw [pages1257 Q pp M S c δ hc,bill1195 Q pp M S c δ hd hc]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tilt1257
#print axioms Erdos366.Skeleton.Neutral.site1257
#print axioms Erdos366.Skeleton.Neutral.ordinaryRequests1257
#print axioms Erdos366.Skeleton.Neutral.cascades1257
#print axioms Erdos366.Skeleton.Neutral.substitution1257
#print axioms Erdos366.Skeleton.Neutral.pages1257
#print axioms Erdos366.Skeleton.Neutral.charged1257
