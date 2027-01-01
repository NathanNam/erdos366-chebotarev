import SK1334End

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


open Finset WindowPrice Profile Sensor ScaledModel ProbeCalculus.Internal.Ctx
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Page1181.fx Page1181.nx
set_option maxHeartbeats 1800000
set_option maxRecDepth 67000
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ) {n : ℕ} {A : Fin n → Test1162 K} {a : ℝ}
    (pp : ∀ i, Page1181 (A i) a) (S c : ℝ)
    {T : L.ι → Type} [∀ j, Finite (T j)] [∀ j, Nonempty (T j)]
    {Γ : ProbeCalculus.Internal.Ctx L.series T}
    {Δ : ∀ m, ProbeCalculus.Internal.Ctx (L.lab m).series (fun j => T (m,j))}
    {y : ∀ j, T j → sample1254 pp}
    (he : (sheets1254 pp L (shifts1256 A a S c)).Ext Γ y)

variable (C : Cascade1162 A) {F : Type} [Field F] (η : K →+* F)

def test1335 (_ : L.ι) (x : sample1254 pp) (i : Fin n) := (pp i).pr (x i)

theorem pages1335 :
    ∀ᶠ j in L.U, (pageEnv1195 pp).Local (Env.pi fun u => env1162 (A u))
      (test1335 L pp j) :=
  .of_forall fun _ _ _ _ e i => (pp i).localMap (e i)

theorem threshold1335 (B : ℝ) (hB : 0 ≤ B) (hS : 0 ≤ S) (ha : -a ≤ S)
    (k : Fin C.n) :
    -(max (start1162 C S) ((C.n:ℝ)*S+B) - start1162 C S) ≤
      shifts1256 A a S c (C.page k) + c := by
  have hk : (k.val:ℝ)+1 ≤ C.n := by exact_mod_cast k.isLt
  have hh := clock56 C S k
  simp only [clock967,Fin.val_castSucc] at hh
  unfold shifts1256
  linarith only [hh,hB,ha,mul_le_mul_of_nonneg_right hk hS,
    le_max_right (start1162 C S) ((C.n:ℝ)*S+B)]

include he in
theorem actual1335 (B : ℝ) (hB : 0 ≤ B) (hS : 0 ≤ S) (ha : -a ≤ S) :
    let s := max (start1162 C S) ((C.n:ℝ)*S+B) - start1162 C S
    (Γ.shift (fun _ => up c)).At (fun _ => up (-s))
      (fun j x => actual1035 (signal1162 C η) (test1335 L pp) j (y j x)) := by
  intro s
  let g := fun k : Fin C.n × Fin C.m => signal1162 C η k.1 k.2
  let r := fun j x => test1335 L pp j (y j x)
  refine recover1034 g r (fun k => shifts1256 A a S c (C.page k.1) + c) (-s)
    (fun k => threshold1335 S c C B hB hS ha k.1) ?_
  intro k
  have hh := (sheetAt1254 pp L (shifts1256 A a S c) (C.page k.1)).ext he
  exact (available1029 (t:=c) hh).map
    (fun _ x => η (arg1162 (A (C.page k.1)) (C.col k.1 k.2) ((pp (C.page k.1)).pr x)))


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.test1335
#print axioms Erdos366.Skeleton.Neutral.pages1335
#print axioms Erdos366.Skeleton.Neutral.threshold1335
#print axioms Erdos366.Skeleton.Neutral.actual1335
