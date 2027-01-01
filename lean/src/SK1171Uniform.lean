import SK1170End
import SK1167End
import SK1158End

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


open Finset Erdos366.Sim Erdos366.Noise
open scoped BigOperators
set_option maxHeartbeats 3900000
set_option maxRecDepth 67000
variable {Λ : Type} {I D : Λ → Type} {N : Λ → ℕ}
    [Fintype Λ] [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]
    [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)]
    {A : Type} [Fintype A] [Nonempty A]
    {U : Type} [Fintype U]
    (W : U → ∀ a, Plan692 (I a) (D a) (N a))
    (x : U → ∀ a, A → ℕ → D a → ℂ)


omit [Nonempty A] in
theorem inflate1171 {D : Type} [Fintype D] [Nonempty D] {B : Type} [Fintype B] [Nonempty B]
    (u : A × B → ℝ) :
    (𝔼 x : (A × D) × B, u (x.1.1,x.2)) = 𝔼 x, u x := by
  rw [← univ_product_univ,expect_product]
  simp only [← univ_product_univ,expect_product,Fintype.expect_const]

def old1171 {F H : Type} (f : ∀ a, A → Fin (N a) → D a → F) :
    ∀ a, A × H → Fin (N a) → D a → F := fun a u => f a u.1

theorem uniform1171 {ε : ℝ} (he : 0 < ε) :
    ∃ m₀ b₀ : ℕ, ∀ (m : ℕ) [NeZero m], m₀ ≤ m → ∀ b ≥ b₀,
    ∀ {F J H : Type} [Fintype H] [Nonempty H] [Field F] [NumberField F] (n : ℕ)
      (g : InfinitePlace F → U) (v : InfinitePlace F) (ω : F), IsPrimitiveRoot ω m →
    ∀ (ψ : (∀ t, Fin (N t) → Fin m) → J → F)
      (z : Option (Layout1106 D N J n) → ℂ) (s : J → ℝ) (M : ℝ)
      (q : Mark1106 D n → ℝ),
    (∀ o, ‖z o‖ = Real.exp (o.elim (-M) (fun j => change1076 (W (g v)) s j - b*fee1076 q j))) →
    ∀ (P : Finset Nat.Primes) [Nonempty P] (w : P → F),
      (∀ t : P, IsPrimitiveRoot (w t) (gridSize b t.val - 1)) →
    ∀ f : ∀ t, A → Fin (N t) → D t → F,
      (∀ a, rev1142 v.embedding (f a) = x (g v) a) →
    ∀ a, (𝔼 j : ∀ t, Fin (N t) → Fin m, 𝔼 u,
      idealCost1131 N (samples1143 (old1171 (H:=H) f) (word1135 P b w)) n (W ∘ g) v
        (fun j => phase1132 ω j (ψ j)) z a j u) ≤ half1140 a (W (g v) a) (x (g v) a) + ε := by
  obtain ⟨m₀,b₀,h⟩ := simultaneous1146 W x he
  refine ⟨m₀,b₀,?_⟩
  intro m im hm b hb F J H iH nH iF iNF n g v ω hw ψ z s M q hz P iP w ht f hf a
  refine Eq.trans_le ?_ (h m hm b hb n g v ω hw ψ z s M q hz P w ht f hf a)
  refine Finset.expect_congr rfl (fun j _ => ?_)
  exact inflate1171 (D:=H) (idealCost1131 N (samples1143 f (word1135 P b w)) n
    (W ∘ g) v (fun k => phase1132 ω k (ψ k)) z a j)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.inflate1171
#print axioms Erdos366.Skeleton.Neutral.old1171
#print axioms Erdos366.Skeleton.Neutral.uniform1171
