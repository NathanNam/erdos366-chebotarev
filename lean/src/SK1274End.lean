import SK1273End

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

def tested1274 (i : Ordinary1178 Q) (z : whole1273 Q pp U L) :=
  arg1162 (A i.1.1) i.1.2 ((pp i.1.1).pr (z.1 i.1.1))

def focal1274 (i : Ordinary1178 Q) (z : whole1273 Q pp U L) :=
  (z.2 i).1 (central1268 Q U i)

def env1274 : Env (whole1273 Q pp U L) :=
  (pageEnv1195 pp).prod (Env.pi fun i : Ordinary1178 Q =>
    (Env.pi fun j : piece1268 Q U i => Env.atom j.val L).prod
      (Env.pi fun _ : Fin 1 => Env.atom (U i).cut.I L))

def base1274 {a : ℝ} (i : Ordinary1178 Q) := up (floor1273 Q (a:=a) S c i)

def enlarged1274 : View Plane (whole1273 Q pp U L) :=
  let V := view1273 Q pp U L S c off
  let W := include1272 V (base1274 Q (a:=a) S c) (tested1274 Q pp U L) univ
  include1272 W (base1274 Q (a:=a) S c) (focal1274 Q pp U L) univ

omit [Finite L] [Nonempty L] in
theorem testTap1274 (i : Ordinary1178 Q) :
    (view1273 Q pp U L S c off).Has (up (site1257 Q (a:=a) S c i)) (tested1274 Q pp U L i) := by
  intro y z h
  exact congrArg (fun t => arg1162 (A i.1.1) i.1.2 ((pp i.1.1).pr t))
    (page1273 Q pp U L S c off i.1.1 h)

omit [Finite L] [Nonempty L] in
theorem typed1274 (i : Ordinary1178 Q) :
    (env1274 Q pp U L).Typed (given1256 Q i).cut.I (tested1274 Q pp U L i) ∧
    (env1274 Q pp U L).Typed (U i).cut.J (focal1274 Q pp U L i) := by
  constructor
  · intro y z h
    have he := (given1256 Q i).typed ((pp i.1.1).localMap (h.1 i.1.1))
    exact congrArg (fun t : 𝓞 K => (t:K) / ((given1256 Q i).d:K)) he
  intro y z h
  exact (h.2 i).1 (central1268 Q U i) le_rfl

theorem install1274 :
    ∀ᶠ S : ℝ in atTop, ∀ c off : ℝ,
    let V := view1273 Q pp U L S c off
    let W := enlarged1274 Q pp U L S c off
    V ≤ W ∧ W.Separates ∧
      (∀ i, W.Has (base1274 Q (a:=a) S c i) (tested1274 Q pp U L i) ∧
            W.Has (base1274 Q (a:=a) S c i) (focal1274 Q pp U L i) ∧
            W.Has (base1274 Q (a:=a) S c i) (fun z => (z.2 i).2 0)) ∧
      ∀ (D : PriceModel) (q : Body D (whole1273 Q pp U L)),
        (Body.view D W + q).cost (env1274 Q pp U L) =
          (Body.view D V + q).cost (env1274 Q pp U L) := by
  have hu : ∀ᶠ S : ℝ in atTop, ∀ i, -oldTop1256 Q i ≤ S :=
    eventually_all.mpr fun i => eventually_ge_atTop _
  filter_upwards [hu,eventually_ge_atTop (-a)] with S ht ha c off V W
  have h₁ := place1272 (env1274 Q pp U L) V (separates1273 Q pp U L S c off)
    (base1274 Q (a:=a) S c) (tested1274 Q pp U L) (testTap1274 Q pp U L S c off)
    (fun i => (typed1274 Q pp U L i).1) (fun i r _ => by
      simp only [base1274,floor1273,temp_up]
      linarith only [ha])
  let V' := include1272 V (base1274 Q (a:=a) S c) (tested1274 Q pp U L) univ
  have hbase (i : Ordinary1178 Q) :
      V'.Has (up (pieces1273 Q U (a:=a) S c off i (central1268 Q U i))) (focal1274 Q pp U L i) :=
    ((stations1273 Q pp U L S c off i).1 _).mono h₁.1
  have h₂ := place1272 (env1274 Q pp U L) V' h₁.2.1
    (base1274 Q (a:=a) S c) (focal1274 Q pp U L) hbase
    (fun i => (typed1274 Q pp U L i).2) (fun i r _ => by
      simp only [base1274,pieces1273,temp_up,tops1211,central1268,ite_true]
      linarith only [ht i])
  have he : V ≤ W := h₁.1.trans h₂.1
  exact ⟨he,h₂.2.1,fun i => ⟨(h₁.2.2.1 i).mono h₂.1,h₂.2.2.1 i,
    ((stations1273 Q pp U L S c off i).2).mono he⟩,
    fun D q => (h₂.2.2.2 D q).trans (h₁.2.2.2 D q)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.tested1274
#print axioms Erdos366.Skeleton.Neutral.focal1274
#print axioms Erdos366.Skeleton.Neutral.env1274
#print axioms Erdos366.Skeleton.Neutral.base1274
#print axioms Erdos366.Skeleton.Neutral.enlarged1274
#print axioms Erdos366.Skeleton.Neutral.testTap1274
#print axioms Erdos366.Skeleton.Neutral.typed1274
#print axioms Erdos366.Skeleton.Neutral.install1274
