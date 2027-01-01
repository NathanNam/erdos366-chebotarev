import SK1128End
import SK653End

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


open Erdos366.Noise
variable {Λ F J : Type} [Field F] {I D : Λ → Type} {N : Λ → ℕ} {n m : ℕ}
    (ω : F) (p : ∀ a, Fin (N a) → Fin m) (ψ : J → F)
set_option maxHeartbeats 1300000
set_option maxRecDepth 36000
local notation "ν₀" => Layout1106 D N J n

def phase1132 : ν₀ → F
  | .inl (.inl ⟨_, .inl _⟩) => 1
  | .inl (.inl ⟨a, .inr (k,_)⟩) => ω ^ (p a k).val
  | .inl (.inr j) => ψ j
  | .inr _ => 1

theorem torsion1132 (hw : IsPrimitiveRoot ω m) (hm : 0 < m) (hψ : phases209 ψ) :
    phases209 (phase1132 (D:=D) (n:=n) ω p ψ) := by
  rintro ((⟨a,i⟩|j)|k)
  · refine ⟨m,hm,?_⟩
    cases i with
    | inl i => exact one_pow _
    | inr i => simp only [phase1132,pow_right_comm ω _ m,hw.pow_eq_one,one_pow]
  · exact hψ j
  exact ⟨1,one_pos,one_pow _⟩

variable [∀ a, Fintype (D a)] [∀ a, DecidableEq (D a)]

theorem track1132 (τ : F →+* ℂ) (z : Option ν₀ → ℂ) (a : Λ)
    (W : Plan692 (I a) (D a) (N a)) :
    rotate1128 τ (phase1132 ω p ψ) z ∘ some ∘ place1076 a ∘ align1074 W =
      phase653 W.labels (τ ω) (p a ∘ Fin.cast W.len) *
        (z ∘ some ∘ place1076 a ∘ align1074 W) := by
  funext h
  obtain ⟨q,rfl⟩ := W.labels.surjective h
  rw [Pi.mul_apply,at653]
  rcases q with i | ⟨j,i⟩
  · simp [rotate1128,lift209,Erdos366.Affine.label,root1074,place1076,phase1132]
  change τ (phase1132 (n:=n) (D:=D) ω p ψ (place1076 a (align1074 W ((W.bs.get j).e i)))) *
    z (some (place1076 a (align1074 W ((W.bs.get j).e i)))) = _
  rw [next1074]
  change τ (ω ^ (p a (Fin.cast W.len j)).val) * _ = _
  rw [map_pow]
  change _ = τ ω ^ (p a (Fin.cast W.len j)).val *
    z (some (place1076 a (align1074 W ((W.bs.get j).e i))))
  rw [next1074]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.phase1132
#print axioms Erdos366.Skeleton.Neutral.torsion1132
#print axioms Erdos366.Skeleton.Neutral.track1132
