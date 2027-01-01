import SK1278End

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

abbrev bundle1279 := joint1276 Q pp U (letters996 P₀ b)
def array1279 (s : Ordinary1178 Q) (k : coords1262 Q s) (z : bundle1279 Q pp P₀ U b) :=
  matrix1270 Q pp P₀ U b w e s k z.1

theorem typing1279 (s : Ordinary1178 Q)
    (hle : (given1256 Q s).cut.I ≤ (U s).cut.I) (k : coords1262 Q s) :
    (env1274 Q pp U (letters996 P₀ b)).Typed (U s).cut.I
      (matrix1270 Q pp P₀ U b w e s k) := by
  intro y z h
  have ht := ((typed1274 Q pp U (letters996 P₀ b) s).1.mono hle) h
  have hn : y.2 s = z.2 s := Prod.ext
    (funext fun j => (h.2 s).1 j ((U s).cut.partition_parts.le j.property))
    (funext fun j => (h.2 s).2 j le_rfl)
  have he (r : orig1270 Q pp P₀ U b) :
      arg1178 Q (old1270 Q pp P₀ U b) s (order1269 Q pp U (letters996 P₀ b) s r).1 =
        tested1274 Q pp U (letters996 P₀ b) s r :=
    source1269 Q pp U (letters996 P₀ b) s r
  have hp (r : orig1270 Q pp P₀ U b) :
      (order1269 Q pp U (letters996 P₀ b) s r).2 = (r.2 s).1 (central1268 Q U s) := rfl
  simp only [matrix1270,table1177,coeff1158,Function.comp_apply,he,ht,hp,part1268,final1268,hn]

theorem ordinary1279 {D : Type} [Field D] (σ : F →+* D)
    (R : Rig F (bundle1279 Q pp P₀ U b) (coords1262 Q))
    (hR : R.coeff = array1279 Q pp P₀ U b w e)
    (hE : R.env = env1276 Q pp U (letters996 P₀ b))
    (hle : ∀ s, (given1256 Q s).cut.I ≤ (U s).cut.I)
    (V : View Plane (bundle1279 Q pp P₀ U b))
    (ha : ∀ i, V.Has (base1274 Q (a:=a) S 0 i) (left1278 Q pp U (letters996 P₀ b) i) ∧
            V.Has (base1274 Q (a:=a) S 0 i) (center1278 Q pp U (letters996 P₀ b) i) ∧
            V.Has (base1274 Q (a:=a) S 0 i) (fun z => (z.1.2 i).2 0)) :
    (mapped332 R σ).Typed (fun i => (U i).cut.I) ∧ ∀ s, mode1178 Q s = true → ∀ k,
      V.Has (up (-S) - (up (S^2) - position1275 Q (a:=a) S 0 s))
        ((mapped332 R σ).coeff s k) := by
  constructor
  · intro s k y z h
    change σ (R.coeff s k y) = σ (R.coeff s k z)
    change R.env.rel (U s).cut.I y z at h
    rw [hE] at h
    rw [hR]
    exact congrArg σ (typing1279 Q pp P₀ U b w e s (hle s) k h.1)
  intro s h
  obtain ⟨hf,hp,hw⟩ := ha s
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
  have hp' : (order1269 Q pp U (letters996 P₀ b) s y.1).2 =
      (order1269 Q pp U (letters996 P₀ b) s z.1).2 := hp hyz
  simp only [array1279,matrix1270,table1177,hg,coeff1158,final1268,Function.comp_apply]
  have hh : (y.1.2 s).2 0 = (z.1.2 s).2 0 := hw hyz
  have hx : tested1274 Q pp U (letters996 P₀ b) s y.1 =
      tested1274 Q pp U (letters996 P₀ b) s z.1 := hf hyz
  rw [he,he,hx,hp',hh]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.bundle1279
#print axioms Erdos366.Skeleton.Neutral.array1279
#print axioms Erdos366.Skeleton.Neutral.typing1279
#print axioms Erdos366.Skeleton.Neutral.ordinary1279
