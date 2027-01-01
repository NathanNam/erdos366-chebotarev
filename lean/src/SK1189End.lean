import SK1188End
import SK1185Mirror
import SK1166PowerBase
import SK1160Roots
import SK1167Ray
import SK1167Matrix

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


open Finset Erdos366.Noise Erdos366.Chain Sensor ScaledModel
open Gauss
attribute [local instance] Cone.costs
set_option maxHeartbeats 10000000
set_option maxRecDepth 96000
variable {K F : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Field F] [NumberField F] [IsGalois ℚ F]
    (ι : K →+* F) (ψ : F →+* AlgebraicClosure K)
    (hψ : ψ.comp ι = algebraMap K (AlgebraicClosure K))
    (τ : F →+* ℂ)
local notation "Ω" => AlgebraicClosure K

def lift1189 (φ : K →+* ℂ) : Ω →+* Ω :=
  letI : IsAlgClosure ℚ Ω := ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ K Ω⟩
  ((conjugator φ).liftNormal Ω).toRingHom

theorem liftBase1189 (φ : K →+* ℂ) (x : K) :
    lift1189 φ (algebraMap K Ω x) = algebraMap K Ω (conjugator φ x) :=
  letI : IsAlgClosure ℚ Ω := ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ K Ω⟩
  AlgEquiv.liftNormal_commutes (conjugator φ) Ω x

variable (P : Finset Nat.Primes) {b : ℕ} (w : P → F)
    (hw : ∀ p : P, IsPrimitiveRoot (w p) (gridSize b p.val - 1))
    (hr : ∀ p : P, ψ (w p) = Seed.root (AlgebraicClosure K) p.val (index995 p.val b))

omit [NumberField F] [IsGalois ℚ K] [IsGalois ℚ F] in
include hψ hr in
theorem direct1189 (x : K) (a : letters996 P b) :
    ψ (ι x + word1135 P b w a) =
      algebraMap K Ω x + symbol996 P b Ω a := by
  rw [map_add,word1160 ψ P b w hr]
  exact congrArg (· + symbol996 P b Ω a) (RingHom.congr_fun hψ x)

include hψ hr hw in
theorem mirror1189 (x : K) (a : letters996 P b) :
    ψ (conjugator τ (ι x + word1135 P b w a)) =
      lift1189 (τ.comp ι) (algebraMap K Ω x) + (symbol996 P b Ω a)⁻¹ := by
  rw [mirror1185 ι τ P b w hw,map_add,map_inv₀,word1160 ψ P b w hr,liftBase1189]
  exact congrArg (· + (symbol996 P b Ω a)⁻¹) (RingHom.congr_fun hψ _)

variable {A D H : Type} [Fintype D] [DecidableEq D] [Fintype H] {N : ℕ}
    (v : FinPlace K) {S₀ : Gauss.System (algebraMap K (AlgebraicClosure K))} (Z : Gauss.Zoom S₀)
    (σ : AlgebraicClosure K →+* (Z.coldLab v).B) (W : Plan692 H D N) {φ : K →+* ℂ}
    (R : Run692 K W φ) (f : A → Fin N → D → K)
    {ν : Z.I → Type} (m : ∀ j, Edge1074 D N → ν j) (z : ∀ j, Option (ν j) → (Z.coldLab v).B)

include hψ in
theorem input1189 (j : (Z.coldLab v).ι) (w' : P → F)
    (hw' : ∀ p : P, IsPrimitiveRoot (w' p) (gridSize (Z.b j.1) p.val - 1))
    (hr' : ∀ p : P, ψ (w' p) = Seed.root (AlgebraicClosure K) p.val (index995 p.val (Z.b j.1)))
    (x : A) (a : D → Fin (N+1) → alphabet998 (Z.coldLab v) P j) (i : D) :
    let U := Fin (N+1) × D
    let r := fun i k (x₀ : A × (D → Fin (N+1) → alphabet998 (Z.coldLab v) P j)) =>
      filled1142 (fun x k i => ι (f x k i)) (word1135 P (Z.b j.1) w') x₀.1 x₀.2 i k
    let data := fun k i x => algebraMap K Ω (f x k i)
    let X : (Z.coldLab v).ι → Type := fun _ => values1035 data
    let g := fun (k : Fin N) (i : D) (v' : values1035 data) => v'.val (k,i)
    let proj := fun _ : (Z.coldLab v).ι => (id : values1035 data → values1035 data)
    let y : X j × (U → alphabet998 (Z.coldLab v) P j) :=
      (assignment1034 (fun k : Fin N × D => data k.1 k.2) x,fun u => a u.2 u.1)
    let ζ := fun j => z j ∘ some ∘ m j ∘ align1074 W
    let gate := fun j => z j none
    let n₀ := fun i => letter998 (X:=X) P Ω σ U (Fin.last N,i) false
    let direct := fun (k : Fin N) i => component1018 P σ proj (k.castSucc,i) (g k i) (RingHom.id Ω) false
    let other := fun (k : Fin N) i => component1018 P σ proj (k.castSucc,i) (g k i) (lift1189 (τ.comp ι)) true
    let out := result1058 (ps:=R.ps) (σ.comp (algebraMap K Ω)) ζ gate direct other n₀
    input1167 W R ι (m j.1) r (mirror1125 τ r) (σ.comp ψ) (z j.1) (x,a) i =
      ζ j.1 (W.e i) * out i j y := by
  intro U r data X g proj y ζ gate n₀ direct other out
  have hdir (k : Fin N) (i : D) :
      (σ.comp ψ) (r i k.castSucc (x,a)) = direct k i j y := by
    change σ (ψ (bare1142 (fun x k i => ι (f x k i)) x i k.castSucc +
      word1135 P (Z.b j.1) w' (a i k.castSucc))) = _
    erw [bare1142,Fin.lastCases_castSucc,direct1189 ι ψ hψ P w' hr' (f x k i) (a i k.castSucc),map_add]
    rfl
  have href (k : Fin N) (i : D) :
      (σ.comp ψ) (mirror1125 τ r i k.castSucc (x,a)) = other k i j y := by
    change σ (ψ (conjugator τ (bare1142 (fun x k i => ι (f x k i)) x i k.castSucc +
      word1135 P (Z.b j.1) w' (a i k.castSucc)))) = _
    erw [bare1142,Fin.lastCases_castSucc,mirror1189 ι ψ hψ τ P w' hw' hr' (f x k i) (a i k.castSucc),map_add]
    rfl
  have hlast (i : D) : (σ.comp ψ) (r i (Fin.last N) (x,a)) = n₀ i j y := by
    change σ (ψ (bare1142 (fun x k i => ι (f x k i)) x i (Fin.last N) +
      word1135 P (Z.b j.1) w' (a i (Fin.last N)))) = _
    erw [bare1142,Fin.lastCases_last,zero_add,word1160 ψ P (Z.b j.1) w' hr' (a i (Fin.last N))]
    rfl
  have hmap : (σ.comp ψ).comp ι = σ.comp (algebraMap K Ω) := congrArg (RingHom.comp σ) hψ
  simp only [input1167,hmap,hdir,href,hlast]
  rfl

include hψ in
theorem box1189 (j : (Z.coldLab v).ι) (w' : P → F)
    (hw' : ∀ p : P, IsPrimitiveRoot (w' p) (gridSize (Z.b j.1) p.val - 1))
    (hr' : ∀ p : P, ψ (w' p) = Seed.root (AlgebraicClosure K) p.val (index995 p.val (Z.b j.1)))
    (c : Plane) :
    let U := Fin (N+1) × D
    let r := fun i k (x₀ : A × (D → Fin (N+1) → alphabet998 (Z.coldLab v) P j)) =>
      filled1142 (fun x k i => ι (f x k i)) (word1135 P (Z.b j.1) w') x₀.1 x₀.2 i k
    let data := fun k i x => algebraMap K Ω (f x k i)
    let X : (Z.coldLab v).ι → Type := fun _ => values1035 data
    let g := fun (k : Fin N) (i : D) (v' : values1035 data) => v'.val (k,i)
    let proj := fun _ : (Z.coldLab v).ι => (id : values1035 data → values1035 data)
    let y := fun p : A × (D → Fin (N+1) → alphabet998 (Z.coldLab v) P j) => (show X j × (U → alphabet998 (Z.coldLab v) P j) from
      (assignment1034 (fun k : Fin N × D => data k.1 k.2) p.1,fun u => p.2 u.2 u.1))
    let ζ := fun j => z j ∘ some ∘ m j ∘ align1074 W
    let gate := fun j => z j none
    let n₀ := fun i => letter998 (X:=X) P Ω σ U (Fin.last N,i) false
    let direct := fun (k : Fin N) i => component1018 P σ proj (k.castSucc,i) (g k i) (RingHom.id Ω) false
    let other := fun (k : Fin N) i => component1018 P σ proj (k.castSucc,i) (g k i) (lift1189 (τ.comp ι)) true
    let out := result1058 (ps:=R.ps) (σ.comp (algebraMap K Ω)) ζ gate direct other n₀
    (box1167 ((Z.coldLab v).series.lab j) (Z.b j.1) (input1167 W R ι (m j.1) r
      (mirror1125 τ r) (σ.comp ψ) (z j.1))).atSite c =
    (∑ i, (finite991 ((Z.coldLab v).series.lab j) (fun s => ζ j.1 (W.e i) * out i j s)
      (Fintype.card D * ((Z.b j.1)^2-1))).atSite c).comap y := by
  intro U r data X g proj y ζ gate n₀ direct other out
  rw [box1167, Leg.place_sum, Body.comap_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Leg.comap_atSite,finiteComap1166]
  have he : (fun u => input1167 W R ι (m j.1) r (mirror1125 τ r) (σ.comp ψ) (z j.1) u i) =
      (fun s => ζ j.1 (W.e i) * out i j s) ∘ y := by
    funext u
    exact input1189 ι ψ hψ τ P v Z σ W R f m z j w' hw' hr' u.1 u.2 i
  rw [he]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lift1189
#print axioms Erdos366.Skeleton.Neutral.liftBase1189
#print axioms Erdos366.Skeleton.Neutral.direct1189
#print axioms Erdos366.Skeleton.Neutral.mirror1189
#print axioms Erdos366.Skeleton.Neutral.input1189
#print axioms Erdos366.Skeleton.Neutral.box1189
