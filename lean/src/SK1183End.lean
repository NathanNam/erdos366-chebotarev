import SK1183Input
import SK1183Powers
import SK1183Loss
import SK1167Actual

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


open Gauss Finset Erdos366.Hermite MvPolynomial OAI.NumberTheory.ExtendedRiemannHypothesis
attribute [local instance] Cone.costs
set_option maxHeartbeats 7500000
set_option maxRecDepth 90000
variable {K F ν X I : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    {e : K →+* F} (S₀ : Gauss.System e)
    [Finite ν] [Finite X] [Nonempty X] [Fintype I]
    (T : Trial F ν X) (P : I → X → MvPolynomial ν F) (n : I → ℕ) (H : I → Plane)

theorem integral1183 :
    ∃ U : Trial F ν X, U.env = T.env ∧ U.tap = T.tap ∧
      (∀ w : ν → ℝ, U.price S₀.arena S₀.cold w =
        (body1183 T P n H S₀.arena S₀.cold w).cost T.env) ∧
      ∀ (p : PriceAt S₀.B) (w : ν → ℝ), U.price S₀.arena p w ≤
        (body1183 T P n H S₀.arena p w).cost T.env := by
  obtain ⟨d,hd,h⟩ := clear1168 (fun x : I × X => P x.1 x.2)
  have he (i : I) (x : X) : C (d:F) * P i x ∈ intPoly ν F := h (i,x)
  refine ⟨append1104 T (power1183 T P n H d he),rfl,rfl,?_,
    fun p w => smaller1183 T P n H d he S₀.arena p w⟩
  intro w
  apply unchanged1183 T P n H d he S₀.arena S₀.cold w (by exact_mod_cast hd.ne')
  change S₀.cold.av (d:S₀.B)⁻¹ ≤ 1
  rw [← map_natCast S₀.arena.emb d,← map_inv₀,S₀.cold_emb]
  exact trivAV_le_one _

variable {Λ J : Type} {D G : Λ → Type}
    [Fintype Λ] [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    [∀ a, Fintype (G a)] [Finite J]
    (N : Λ → ℕ) (T₀ : Trial F J X)
    (r c : ∀ a, D a → Fin (N a+1) → X → F) (m : ℕ) (h : ℝ) (b : ℕ)
    (W : ∀ a, Plan692 (G a) (D a) (N a)) {φ : K →+* ℂ}
    (R : ∀ a, Run692 K (W a) φ)
local notation "ν₀" => Option (Layout1106 D N J m)
local notation "T₁" => embed1105 T₀ (some ∘ aux1106 (D:=D) (n:=m) N)
local notation "P₁" => fun i : Σ a, D a => fun x => input1183 (W (Sigma.fst i)) (R (Sigma.fst i)) e (place1076 (P:=Mark1106 D m) (J:=J) (Sigma.fst i)) (r (Sigma.fst i)) (c (Sigma.fst i)) x (Sigma.snd i)
local notation "n₁" => fun i : Σ a, D a => Fintype.card (D (Sigma.fst i)) * (b^2 - 1)

omit [Finite X] [Nonempty X] in
theorem site1183 (L : PriceModel) {A : Type} [Fintype A] (f : A → Leg L X) (z : Plane) :
    (∑ i, f i).atSite z = ∑ i, (f i).atSite z := by
  let g : Leg L X →+ Body L X :=
    { toFun := fun M => M.atSite z
      map_zero' := Leg.atSite_zero _
      map_add' := fun M N => Leg.atSite_add M N z }
  exact map_sum g f univ

def pert1183 (p : PriceAt S₀.B) (w : ν₀ → ℝ) : Body p.lab X :=
  Body.view p.lab T₀.tap + (auxBody1155 T₀ (some ∘ aux1106 (D:=D) (n:=m) N) S₀.arena p w +
    (∑ a, box1167 p.lab b (input1167 (W a) (R a) e (place1076 a)
      (r a) (c a) S₀.arena.emb (S₀.arena.x w))).atSite (up h))

omit [Nonempty X] [NumberField F] in
theorem identify1183 (p : PriceAt S₀.B) (w : ν₀ → ℝ) :
    body1183 T₁ (P₁) (n₁) (fun _ => up h) S₀.arena p w =
      pert1183 S₀ N T₀ r c m h b W R p w := by
  rw [body1183,Trial.body,add_assoc,Fintype.sum_sigma,pert1183,site1183]
  simp only [Arena.eval,value1183,box1167,site1183]
  rfl

theorem actual1183 :
    ∃ U : Trial F ν₀ X, U.env = T₀.env ∧ U.tap = T₀.tap ∧
      (∀ w, U.price S₀.arena S₀.cold w =
        (Body.view S₀.cold.lab T₀.tap +
          perturbed1167 S₀ N T₀ r c m h b W R w).cost T₀.env) ∧
      ∀ (p : PriceAt S₀.B) (w : ν₀ → ℝ), U.price S₀.arena p w ≤
        (pert1183 S₀ N T₀ r c m h b W R p w).cost T₀.env := by
  obtain ⟨U,he,ht,hc,hl⟩ := integral1183 S₀ T₁ (P₁) (n₁) (fun _ => up h)
  refine ⟨U,he,ht,fun w => (hc w).trans ?_,fun p w => (hl p w).trans ?_⟩
  · rw [identify1183]
    rfl
  · rw [identify1183]
    exact le_rfl


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.integral1183
#print axioms Erdos366.Skeleton.Neutral.site1183
#print axioms Erdos366.Skeleton.Neutral.pert1183
#print axioms Erdos366.Skeleton.Neutral.identify1183
#print axioms Erdos366.Skeleton.Neutral.actual1183
