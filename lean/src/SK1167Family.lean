import SK1167Block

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


open Gauss MvPolynomial Erdos366.Hermite
set_option maxHeartbeats 5200000
set_option maxRecDepth 82000
variable {Λ X F J : Type} [Field F] [Fintype Λ] {D : Λ → Type} [∀ a, Fintype (D a)]
    (N : Λ → ℕ) (T : Trial F J X)
    (r : ∀ a, D a → Fin (N a+1) → X → F) (n : ℕ) (H : ℝ)
    (hr : ∀ a i k u, IsIntegral ℤ (r a i k u))


variable [Algebra ℚ F] (b : ℕ) (Y : ∀ a, X → D a → MvPolynomial (Option (Layout1106 D N J n)) F)
    (Z : ∀ a, Matrix (D a) (D a) (MvPolynomial (Layout1106 D N J n) F))



open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
variable [∀ a, DecidableEq (D a)] (L₀ : PriceModel) [Algebra ℚ L₀.K] (σ : F →+* L₀.K)
    (z : Option (Layout1106 D N J n) → L₀.K)

variable (inputs : ∀ a, X → D a → L₀.K)
  (Phi : Λ → MvPolynomial (Option (Layout1106 D N J n)) F)

/-- One power box per cascade. The same site and layout serve the whole product. -/
theorem family1167 (A : Body L₀ X)
    (hA : A.Gen (T.gears.mapCoeff (eval₂Hom σ (z ∘ some ∘ aux1106 N))))
    (hn : n+1 = b^2) (hq : ∀ q, algebraMap ℚ L₀.K q ∈ L₀.int)
    (hp : ∀ a, eval₂Hom σ z (Phi a) ∈ L₀.int)
    (hm : ∀ a i j, z (some (marker1117 N n a i j)) ∈ L₀.int)
    (hZ : ∀ a i j, eval₂Hom σ z (twist250 (Z a) i j) ∈ L₀.int)
    (hy : ∀ a, ∃ (B : Matrix (D a) (D a) L₀.K) (w : D a → L₀.K),
       (∀ i j, B i j ∈ L₀.int) ∧ (∀ i, w i ∈ L₀.int) ∧
       ∀ u i, eval₂Hom σ z (Y a u i) = inputs a u i + (∑ j, B i j * inputs a u j) + w i) :
    (deform197 (joint1106 N T r n H hr) (fun u k =>
       (∏ a, (Phi a)^b) * array1118 N T r n H hr b Y Z u k)).mapCoeff (eval₂Hom σ z) ∈
      (A + (∑ a, box1167 L₀ b (inputs a)).atSite (up H)).lower := by
  let T₁ := embed1105 T (aux1106 (D:=D) (n:=n) N)
  let R := right1154 N T r n H hr
  let g := fun (u : X) (k : T₁.gears.idx) =>
    eval₂Hom σ (z ∘ some ∘ aux1106 N) (T.gears.coeff u k)
  let f := fun (k : R.gears.idx) a u =>
    (eval₂Hom σ z (Phi a))^b * eval₂Hom σ z
      (block1115 (marker1117 (D:=D) (J:=J) N n a) b (Y a u) (Z a) (fun i => k ⟨a,i⟩))
  let h := fun (u : X) (k : R.gears.idx) => (∏ a, f k a) u
  have hh := fold392 R (up H) (fun _ => rfl) (∑ a, box1167 L₀ b (inputs a)) h
    (fun k => Leg.prod_mem_sum Finset.univ (M:=fun a => box1167 L₀ b (inputs a)) (f:=f k)
      (fun a _ => block1167 L₀ σ z (marker1117 (D:=D) (J:=J) N n a) b (Y a) (Z a) (inputs a)
        hn hq _ (hp a) (hm a) (hZ a) (hy a) (fun i => k ⟨a,i⟩)))
  refine placed1153 T₁ R L₀ A _ g h hA hh
    (fun u k => eval₂Hom σ z ((∏ a, (Phi a)^b) * array1118 N T r n H hr b Y Z u k)) ?_
  intro u k
  simp only [g,array1118,map_mul,map_prod,map_pow,eval₂Hom_rename,h,Finset.prod_apply,f,Finset.prod_mul_distrib]
  rw [mul_left_comm]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.family1167
