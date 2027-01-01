import SK1144End
import SK1145End
import SK1131End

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

theorem simultaneous1146 {ε : ℝ} (he : 0 < ε) :
    ∃ m₀ b₀ : ℕ, ∀ (m : ℕ) [NeZero m], m₀ ≤ m → ∀ b ≥ b₀,
    ∀ {F J : Type} [Field F] [NumberField F] (n : ℕ)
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
      idealCost1131 N (samples1143 f (word1135 P b w)) n (W ∘ g) v
        (fun j => phase1132 ω j (ψ j)) z a j u) ≤ half1140 a (W (g v) a) (x (g v) a) + ε := by
  choose u t h using fun d : U × Λ => physical1144 d.2 (W d.1 d.2) (x d.1 d.2) he
  refine ⟨univ.sup u,univ.sup t,?_⟩
  intro m im hm b hb F J iF iNF n g v ω hw ψ z s M q hz P iP w ht f hf a
  have hd := (onDisk1075 (W (g v) a) (place1076 a) (change1076 (W (g v)) s)
    (fee1076 q) (fun _ => rfl) (fun _ => rfl) b M z hz).2
  exact h (g v,a) m ((le_sup (f:=u) (mem_univ _)).trans hm) b
    ((le_sup (f:=t) (mem_univ _)).trans hb) n v.embedding ω hw ψ z hd P w ht f (hf a)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.simultaneous1146
