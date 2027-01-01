import SK1409End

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


section
open Finset
variable {A Z F R X : Type} [Fintype A] [DecidableEq A] [Fintype Z] [DecidableEq Z]
    [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R] [Fintype X]
    (l h p q : F → ℝ) (s : X → F → ℂ) (e : A ⊕ (Z × R) ≃ F) (C : Z → ℝ)

theorem padded1410 (hi : Function.Injective h) (hp : ∀ i, q i < p i)
    (hz : ∀ x y, s x (e (.inl y)) = 0)
    (hc : ∀ z, feasible918 (fun _ => ()) (fun i => l (e (.inr (z,i))))
      (fun i => h (e (.inr (z,i)))) (fun i => p (e (.inr (z,i))))
      (fun i => q (e (.inr (z,i)))) (fun x i => s x (e (.inr (z,i)))) (C z)) :
    feasible918 (fun _ => ()) l h p q s
      ((∑ y, zeroCost914 (p (e (.inl y))) (q (e (.inl y)))) + ∑ z, C z) := by
  refine physical918 (fun _ => ()) l h p q s e hi _ C ?_ hc
  have hf : Function.Injective (fun y : A => h (e (.inl y))) :=
    hi.comp (e.injective.comp Sum.inl_injective)
  obtain ⟨w,we,wg,wL,wU,wl,hw⟩ := zero916 (X:=X)
    (fun _ : A => ()) (fun y => l (e (.inl y))) (fun y => h (e (.inl y)))
    (fun y => p (e (.inl y))) (fun y => q (e (.inl y))) hf (fun _ => hp _)
  refine ⟨w,we,wg,wL,wU,wl,?_⟩
  rw [show (fun x y => s x (e (.inl y))) = (fun _ => (0 : A → ℂ)) by
    exact funext fun x => funext (hz x)]
  exact hw.le

end
open Finset WindowPrice Profile Gauss ScaledModel
attribute [local instance] Cone.costs Test1162.fx Test1162.nx Tap1162.fy Tap1162.gy
set_option maxHeartbeats 480000
set_option maxRecDepth 78000
variable {K : Type} [Field K] [NumberField K] {φ : InfinitePlace K → (K →+* ℂ)}
    (T : Test1162 K) (Q : Modes1162 T φ)
    (D₀ : PairData181)
    (Z₀ : Zoom (system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K))) (v₀ : FinPlace K)

open Sensor
variable {n : ℕ} (k : Fin (n+1))
local notation "D" => labels1392 T Q
local notation "J" => Shell901 D k.val
local notation "Y" => Missing917 D k
local notation "I₀" => interval1392 T Q

variable (g : Factor) {t : ℝ} (ht : 0 < t) (a : ℝ)
local notation "ix" => lookup1405 T Q k
local notation "ρ" => factor1165 I₀ g (k:=Fin.val k)
local notation "edge" => edge912 I₀ (reciprocal1406 g) t

local notation "H₀" => page1406 T Q k g a ht
local notation "P₀" => sector1406 T Q k
local notation "B₀" => band1406 T Q k g ht

variable (v : InfinitePlace K)

variable (b : Fin Q.k)
local notation "I₁" => Fin (Block1162.m (Q.block b))
local notation "C₀" => I₁ × Shell901 D n

local notation "embed" => (@Sigma.mk (Fin (Modes1162.k Q)) (fun r => Fin (Block1162.m (Modes1162.block Q r))) b)
local notation "path" => promote1409 T Q (n:=n) b
local notation "lo" => (fun c : C₀ => edge (path c) k.val)
local notation "hi" => (fun c : C₀ => edge (path c) (k.val+1))
local notation "ω" => Sector.mass (Block1162.sector (Q.block b))
local notation "costL" => (fun c : C₀ => ω / lo c)
local notation "costR" => (fun c : C₀ => ω / hi c)
local notation "xs" => (fun (x : J → T.X) (c : C₀) => signals1408 T Q k g ht a v x (path c))

def added1410 := ∑ y : Missing1404 embed k, zeroCost914 (costL y.val) (costR y.val)

theorem node1410 {κ : ℝ} (hk : 0 < κ)
    (h : Function.Injective (fun c : Column911 D n => edge c (k.val+1))) :
    @feasible918 Unit (J → T.X) (H₀).fx C₀ _ _ (fun _ => ()) lo hi costL costR xs
      (added1410 T Q k g (t:=t) b + ∑ z : J, price510 T (Q.block b) κ v (φ v) / (κ * (ρ z).val)) := by
  let _ : Fintype (J → T.X) := (H₀).fx
  have hi' : Function.Injective hi := h.comp (inj1409 T Q b)
  have hp (c : C₀) : costR c < costL c :=
    div_lt_div_of_pos_left (Sector.mass_pos _) (pos912 _ _ ht.le _ _)
      (increasing912 I₀ (reciprocal1406 g) ht (path c) k.val (Nat.le_of_lt_succ k.isLt))
  exact padded1410 lo hi costL costR xs (divide1404 embed k)
    (fun z => price510 T (Q.block b) κ v (φ v) / (κ * (ρ z).val)) hi' hp
    (fun x y => silent1408 T Q k g ht a v x (miss1404 embed k y))
    (fun z => cost1409 T Q k g ht a v b z hk h)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.padded1410
#print axioms Erdos366.Skeleton.Neutral.added1410
#print axioms Erdos366.Skeleton.Neutral.node1410
