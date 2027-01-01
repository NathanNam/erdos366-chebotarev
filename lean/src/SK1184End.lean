import SK1183End
import SK197Extend
import SK1171End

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


open Gauss Finset
attribute [local instance] Cone.costs
set_option maxHeartbeats 6500000
set_option maxRecDepth 93000
variable {K : Type} [Field K] [NumberField K] (D₀ : PairData181)
local notation "A₀" => system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K)
variable (Q : Gauss.Zoom (system196 D₀ (algebraMap K (AlgebraicClosure K)) (embedding196 K))) (v : FinPlace K)
    {F : ℕ → Type} [∀ b, Field (F b)] [∀ b, NumberField (F b)]
    (ι : ∀ b, K →+* F b) (j : ∀ b, F b →+* AlgebraicClosure K)
    {X J : ℕ → Type} [∀ b, Finite (X b)] [∀ b, Nonempty (X b)] [∀ b, Finite (J b)]
    {Λ : Type} {D G : Λ → Type}
    [Fintype Λ] [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    [∀ a, Fintype (G a)]
    (N : Λ → ℕ) (T : ∀ b, Trial (F b) (J b) (X b))
    (r : ∀ b a, D a → Fin (N a+1) → X b → F b)
    (c : ∀ b, InfinitePlace (F b) → ∀ a, D a → Fin (N a+1) → X b → F b)
    (m : ℕ → ℕ) (h : ℕ → ℝ)
    (W : ∀ b, InfinitePlace (F b) → ∀ a, Plan692 (G a) (D a) (N a))
    (φ : ∀ b, InfinitePlace (F b) → (K →+* ℂ))
    (R : ∀ b i a, Run692 K (W b i a) (φ b i))
    (w : ∀ b, InfinitePlace (F b) → Option (Layout1106 D N (J b) (m b)) → ℝ)
local notation "A₁" => fun b => system196 D₀ (ι b) (RingHom.comp (embedding196 K) (j b))

def price1184 (b : ℕ) (i : InfinitePlace (F b)) (p : PriceAt D₀.r.field) : ℝ :=
  (pert1183 ((A₁) b) N (T b) (r b) (c b i) (m b) (h b) b (W b i)
    (R b i) p (w b i)).cost (T b).env

theorem shared1184 (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ s : Q.I in Q.U.toFilter, ∀ i : InfinitePlace (F (Q.b s)), ∀ u : ℝ,
      let b := Q.b s
      let A := (A₁) b
      (Body.view A.cold.lab (T b).tap +
        perturbed1167 A N (T b) (r b) (c b i) (m b) (h b) b (W b i)
          (R b i) (w b i)).cost (T b).env - u <
        price1184 D₀ ι j N T r c m h W φ R w b i ((A₀).lab (Q.cold v s)) - u + ε := by
  choose U _henv _htap hc hl using fun b i =>
    actual1183 ((A₁) b) N (T b) (r b) (c b i) (m b) (h b) b (W b i) (R b i)
  let L := fun b i => extend197 (j b) (U b i)
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  have hv : (A₀).Valid := valid196 (core196 D₀ _ _)
  have hx := losses1183 Q v hv (D:=fun b => InfinitePlace (F b))
    (ν:=fun b _ => Option (Layout1106 D N (J b) (m b))) (X:=fun b _ => X b)
    L w ε he
  filter_upwards [hx] with s hs i u
  have ht := hs i
  let b := Q.b s
  let p := (A₀).lab (Q.cold v s)
  have e₀ : (A₀).coldPrice (L b i) (w b i) =
      (U b i).price ((A₁) b).arena ((A₁) b).cold (w b i) :=
    price197 D₀ (j b) (embedding196 K) (U b i) D₀.r.lab (w b i)
  have e₁ : (L b i).price (A₀).arena p (w b i) =
      (U b i).price ((A₁) b).arena p (w b i) :=
    price197 D₀ (j b) (embedding196 K) (U b i) p (w b i)
  change (A₀).coldPrice (L b i) (w b i) < (L b i).price (A₀).arena p (w b i) + ε at ht
  rw [e₀,e₁,hc] at ht
  have hf := ht.trans_le (add_le_add (hl b i p (w b i)) (le_refl ε))
  change _ - u < price1184 D₀ ι j N T r c m h W φ R w b i p - u + ε
  rw [sub_add_eq_add_sub]
  exact sub_lt_sub_right hf u

theorem averaged1184 (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ s : Q.I in Q.U.toFilter, ∀ t : InfinitePlace (F (Q.b s)) → ℝ,
      let b := Q.b s
      let A := (A₁) b
      (∑ i : InfinitePlace (F b), (Place.inf i).weight *
        (t i + (Body.view A.cold.lab (T b).tap +
          perturbed1167 A N (T b) (r b) (c b i) (m b) (h b) b (W b i)
            (R b i) (w b i)).cost (T b).env)) ≤
      (∑ i : InfinitePlace (F b), (Place.inf i).weight *
        (t i + price1184 D₀ ι j N T r c m h W φ R w b i ((A₀).lab (Q.cold v s)))) + ε := by
  filter_upwards [shared1184 D₀ Q v ι j N T r c m h W φ R w ε he] with s hs t
  intro b A
  have scale : ∑ i : InfinitePlace (F b), (Place.inf i).weight * ε = ε := by
    rw [← sum_mul,Place.sum_weight_inf,one_mul]
  conv_rhs => rhs; rw [← scale]
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_add,add_assoc]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Place.inf i).weight_pos.le
  simpa only [sub_zero] using (hs i 0).le


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.price1184
#print axioms Erdos366.Skeleton.Neutral.shared1184
#print axioms Erdos366.Skeleton.Neutral.averaged1184
