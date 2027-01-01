import SK1274End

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
variable {K F : Type} [Field K] [NumberField K] [Field F]
    {v : FinPlace K} {κ : ℝ} {n : ℕ} {A : Fin n → Test1162 K}
    {φ : InfinitePlace K → (K →+* ℂ)} (Q : Partition1162 A φ)
    {a : ℝ} (pp : ∀ i, Page1181 (A i) a)
    (P₀ : Finset Nat.Primes) (U : ∀ i, Win K (signal1256 Q i))
    (b : ℕ) (w : P₀ → F) (e : K →+* F)
open Gauss PowerPrice Erdos366.Noise
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators


variable (S c off : ℝ)
def position1275 {a : ℝ} (s : Ordinary1178 Q) :=
  up (S^2+S) + base1274 Q (a:=a) S c s

theorem atFloor1275 :
    ∀ s : Ordinary1178 Q,
      up (-S) - (up (S^2) - position1275 Q (a:=a) S c s) =
        base1274 Q (a:=a) S c s := by
  intro s
  rw [position1275,up_add,up_neg]
  abel

theorem access1275 {D : Type} [Field D] (σ : F →+* D)
    (R : Rig F (orig1270 Q pp P₀ U b) (coords1262 Q))
    (hR : R.coeff = matrix1270 Q pp P₀ U b w e)
    (V : View Plane (orig1270 Q pp P₀ U b)) (s : Ordinary1178 Q) (h : mode1178 Q s = true)
    (hf : V.Has (base1274 Q (a:=a) S c s) (tested1274 Q pp U (letters996 P₀ b) s))
    (hp : V.Has (base1274 Q (a:=a) S c s) (focal1274 Q pp U (letters996 P₀ b) s))
    (hw : V.Has (base1274 Q (a:=a) S c s) (fun z => (z.2 s).2 0)) :
    ∀ k, V.Has (up (-S) - (up (S^2) - position1275 Q (a:=a) S c s))
      ((mapped332 R σ).coeff s k) := by
  obtain ⟨g,hg⟩ := left1177 (mode1178 Q s) h
  intro k
  rw [atFloor1275]
  obtain ⟨d,rfl⟩ := g.surjective k
  intro y z hyz
  change σ (R.coeff s (g d) y) = σ (R.coeff s (g d) z)
  rw [hR]
  have he (r : orig1270 Q pp P₀ U b) :
      arg1178 Q (old1270 Q pp P₀ U b) s (order1269 Q pp U (letters996 P₀ b) s r).1 =
        tested1274 Q pp U (letters996 P₀ b) s r :=
    source1269 Q pp U (letters996 P₀ b) s r
  have hp' : (order1269 Q pp U (letters996 P₀ b) s y).2 =
      (order1269 Q pp U (letters996 P₀ b) s z).2 := hp hyz
  simp only [matrix1270,table1177,hg,coeff1158,final1268,Function.comp_apply]
  have hh : (y.2 s).2 0 = (z.2 s).2 0 := hw hyz
  rw [he,he,hf hyz,hp',hh]

theorem threshold1275 :
    ∀ᶠ S : ℝ in atTop, ∀ (L : Type) [Finite L] [Nonempty L] (c off : ℝ),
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
  filter_upwards [hu,eventually_ge_atTop (-a)] with S ht ha L _ _ c off V W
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
theorem ready1275 :
    ∀ᶠ S : ℝ in atTop, ∀ (b : ℕ) (w : P₀ → F) (e : K →+* F)
    {D : Type} [Field D] (σ : F →+* D)
    (R : Rig F (orig1270 Q pp P₀ U b) (coords1262 Q)),
    R.coeff = matrix1270 Q pp P₀ U b w e → ∀ c off : ℝ,
    let W := enlarged1274 Q pp U (letters996 P₀ b) S c off
    let V := view1273 Q pp U (letters996 P₀ b) S c off
    let Y := env1274 Q pp U (letters996 P₀ b)
    W.Separates ∧
      (∀ s, mode1178 Q s = true → ∀ k,
        W.Has (up (-S) - (up (S^2) - position1275 Q (a:=a) S c s))
          ((mapped332 R σ).coeff s k)) ∧
      ∀ (L₀ : PriceModel) (q : Body L₀ (orig1270 Q pp P₀ U b)),
        (Body.view L₀ W + q).cost Y = (Body.view L₀ V + q).cost Y := by
  filter_upwards [threshold1275 Q pp U] with S hs b w e D _ σ R hR c off W V Y
  have : Nonempty (letters996 P₀ b) := ⟨fun _ => ⟨0,zero_lt_one.trans (Seed.one_lt_q ..)⟩⟩
  obtain ⟨_,hsep,ha,hp⟩ := hs (letters996 P₀ b) c off
  refine ⟨hsep,fun s hm => ?_,hp⟩
  obtain ⟨hf,hx,hw⟩ := ha s
  exact access1275 Q pp P₀ U b w e S c σ R hR W s hm hf hx hw

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.position1275
#print axioms Erdos366.Skeleton.Neutral.atFloor1275
#print axioms Erdos366.Skeleton.Neutral.access1275
#print axioms Erdos366.Skeleton.Neutral.threshold1275
#print axioms Erdos366.Skeleton.Neutral.ready1275
