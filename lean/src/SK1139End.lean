import SK1137End
import SK1138End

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


open Erdos366.Noise Erdos366.Head Erdos366.Chain Finset
open scoped BigOperators
set_option maxHeartbeats 2500000
set_option maxRecDepth 52000
variable {I D A : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype A] (ρ : I → ℝ) (bs : List (Link I D)) (e k : D → I) (p : D → ℝ)
    (x : A → ℕ → D → ℂ) (μ : ℕ → D → ℂ) (key : ℕ → D → I)
    (hk : ∀ j, Function.Injective (key j))

variable [Nonempty A] (hb : Function.Bijective (Erdos366.Affine.label bs e))

include hk in
theorem average1139 (hi : Function.Injective k) (hp : ∀ i, 0 ≤ p i)
    {ε : ℝ} (he : 0 < ε) :
    ∃ m₀ b₀ : ℕ, ∀ m ≥ m₀, ∀ b ≥ b₀, ∀ ω : ℂ, IsPrimitiveRoot ω m → ∀ z ∈ torus ρ,
      ∀ (P : Finset Nat.Primes) [Nonempty P] {F : Type} [Field F]
        (τ : F →+* ℂ) (w : P → F),
      (∀ t : P, IsPrimitiveRoot (w t) (gridSize b t.val - 1)) →
      (𝔼 j : Fin bs.length → Fin m, 𝔼 s, 𝔼 a : I → letters996 P b,
        ideal1136 ρ bs e k p x μ key (phase653 hb ω j * z)
          (τ ∘ word1135 P b w ∘ a) s) ≤ target1138 bs p x μ key hk + ε := by
  have he' := half_pos he
  obtain ⟨u,hu⟩ := eventually_atTop.mp (reference1138 ρ bs e k p x μ key hk hb hi hp he')
  obtain ⟨v,hv⟩ := eventually_atTop.mp (compare1137 ρ bs e k p x μ key hk hi hp he')
  refine ⟨u+1,v,?_⟩
  intro m hm b hb' ω hw z hz P iP F iF τ w h
  have hm' : 0 < m := by omega
  have : NeZero m := ⟨hm'.ne'⟩
  have hlo (j : Fin bs.length → Fin m) := hv b hb' _
    (activate653 hb hw hm' j hz).2.2.2 P τ w h
  refine (expect_le_expect (s:=univ) fun j _ => hlo j).trans ?_
  rw [expect_add_distrib,Fintype.expect_const]
  exact (add_le_add (hu m (by omega) ω hw z hz).le le_rfl).trans_eq
    (by rw [add_assoc,add_halves])

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.average1139
