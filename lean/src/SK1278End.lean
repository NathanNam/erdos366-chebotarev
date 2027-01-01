import SK1277End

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

open OAI.NumberTheory.ExtendedRiemannHypothesis
variable (U : ∀ i, Win K (signal1256 Q i)) (L : Type) [Finite L] [Nonempty L]
    (S c off : ℝ)

def left1278 (s : Ordinary1178 Q) (z : joint1276 Q pp U L) := tested1274 Q pp U L s z.1
def center1278 (s : Ordinary1178 Q) (z : joint1276 Q pp U L) := focal1274 Q pp U L s z.1

def installedView1278 (β : ℝ) :=
  let V := cascadeView1277 Q pp U L S off β
  let W := include1272 V (base1274 Q (a:=a) S 0) (left1278 Q pp U L) univ
  include1272 W (base1274 Q (a:=a) S 0) (center1278 Q pp U L) univ

theorem jointInstall1278 :
    ∀ᶠ S : ℝ in atTop, ∀ (L : Type) [Finite L] [Nonempty L] (off β : ℝ), -a ≤ β →
    let V := fullView1277 Q pp U L S off
    let W := installedView1278 Q pp U L S off β
    V ≤ W ∧ W.Separates ∧
      (∀ i, W.Has (base1274 Q (a:=a) S 0 i) (left1278 Q pp U L i) ∧
            W.Has (base1274 Q (a:=a) S 0 i) (center1278 Q pp U L i) ∧
            W.Has (base1274 Q (a:=a) S 0 i) (fun z => (z.1.2 i).2 0)) ∧
      (∀ t, W.Has (colder1277 Q S β t) (bare1276 Q pp U L t) ∧
        W.Has (noiseSite1277 Q S t) (noiseCoord1277 Q pp U L t)) ∧
      ∀ (D : PriceModel) (q : Body D (joint1276 Q pp U L)),
        (Body.view D W + q).cost (env1276 Q pp U L) =
          (Body.view D V + q).cost (env1276 Q pp U L) := by
  have hu : ∀ᶠ S : ℝ in atTop, ∀ i, -oldTop1256 Q i ≤ S :=
    eventually_all.mpr fun i => eventually_ge_atTop _
  filter_upwards [hu,eventually_ge_atTop (-a)] with S ht ha L _ _ off β hb V W
  let f := (Prod.fst : joint1276 Q pp U L → _)
  let E := env1276 Q pp U L
  let B := cascadeView1277 Q pp U L S off β
  have h := cascade1277 Q pp U L S off hb
  have hv : (view1273 Q pp U L S 0 off).comap f ≤ B := le_sup_left.trans h.1
  have h₁ := place1272 E B h.2.1
    (base1274 Q (a:=a) S 0) (left1278 Q pp U L)
    (fun i => ((testTap1274 Q pp U L S 0 off i).comap f).mono hv)
    (I:=fun i => (given1256 Q i).cut.I)
    (fun i {_ _} r => (typed1274 Q pp U L i).1 r.1) (fun i r _ => by
      simp only [base1274,floor1273,temp_up]
      linarith only [ha])
  let V' := include1272 B (base1274 Q (a:=a) S 0) (left1278 Q pp U L) univ
  have hbase (i : Ordinary1178 Q) :
      V'.Has (up (pieces1273 Q U (a:=a) S 0 off i (central1268 Q U i))) (center1278 Q pp U L i) :=
    (((stations1273 Q pp U L S 0 off i).1 _).comap f).mono (hv.trans h₁.1)
  have h₂ := place1272 E V' h₁.2.1
    (base1274 Q (a:=a) S 0) (center1278 Q pp U L) hbase
    (I:=fun i => (U i).cut.J)
    (fun i {_ _} r => (typed1274 Q pp U L i).2 r.1) (fun i r _ => by
      simp only [base1274,pieces1273,temp_up,tops1211,central1268,ite_true]
      linarith only [ht i])
  have he : B ≤ W := h₁.1.trans h₂.1
  exact ⟨h.1.trans he,h₂.2.1,fun i => ⟨(h₁.2.2.1 i).mono h₂.1,h₂.2.2.1 i,
    (((stations1273 Q pp U L S 0 off i).2).comap f).mono (hv.trans he)⟩,
    fun t => ⟨((h.2.2.1 t).1).mono he,((h.2.2.1 t).2).mono he⟩,
    fun D q => (h₂.2.2.2 D q).trans ((h₁.2.2.2 D q).trans (h.2.2.2 D q))⟩


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.left1278
#print axioms Erdos366.Skeleton.Neutral.center1278
#print axioms Erdos366.Skeleton.Neutral.installedView1278
#print axioms Erdos366.Skeleton.Neutral.jointInstall1278
