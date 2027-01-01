import SK453End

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


open Gauss PowerPrice Finset WindowPrice
variable {F : Type} [Field F] {K X J D : Type} [Field K] {A : Env X} {N M : ℕ}
    (P : WindowPrice.Mux K A J D M) (b : ℝ)
    (w η : F) (p : Fin M → Fin N) (c : D → Fin (M+1) → Fin 4)
local notation "ν₀" => Var (P.Assign b) P.Term
set_option maxHeartbeats 5100000
set_option maxRecDepth 17000

def rotate659 : ν₀ → F
  | .inl ⟨_,j,none⟩ => Fin.cases 1 (fun l => w^(p l).val) j
  | .inl ⟨s,j,some _⟩ => η^(c s j).val
  | .inr _ => 1

theorem finite659 (hw : w^N = 1) (hn : 0 < N) (hη : η^4 = 1) :
    phases209 (rotate659 P b w η p c) := by
  rintro (⟨s,j,_|t⟩|k)
  · refine ⟨N,hn,?_⟩
    refine Fin.cases ?_ (fun l => ?_) j
    · simp [rotate659]
    · simp only [rotate659,Fin.cases_succ]
      rw [pow_right_comm,hw,one_pow]
  · refine ⟨4,by decide,?_⟩
    simp only [rotate659]
    rw [pow_right_comm,hη,one_pow]
  · exact ⟨1,one_pos,one_pow _⟩

variable (τ : F →+* ℂ) (z : Option (Var (P.Assign b) P.Term) → ℂ)
def shell659 (q : Option ν₀) : ℂ := τ (lift209 (rotate659 P b w η p c) q) * z q

local notation "Z₀" => shell659 P b w η p c τ z

theorem radius659 (hw : w^N = 1) (hn : 0 < N) (hη : η^4 = 1) (q : Option ν₀) :
    ‖Z₀ q‖ = ‖z q‖ := by
  obtain ⟨n,hp,he⟩ := phasesLift209 (finite659 P b w η p c hw hn hη) q
  have hu : ‖τ (lift209 (rotate659 P b w η p c) q)‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.ne').mp
    rw [← norm_pow,← map_pow,he,map_one,norm_one]
  rw [shell659,norm_mul,hu,one_mul]

theorem noise659 (s : D) (j : Fin (M+1)) (l : P.Piece s) :
    Z₀ (some (.inl ⟨s,j,some l⟩)) =
      τ (η^(c s j).val) * z (some (.inl ⟨s,j,some l⟩)) := by
  rfl

variable [Fintype D]
local notation "U₀" => noise298 P b
local notation "f₀" => ins331 (F:=F) U₀

theorem edge659 (s : D) (j : Fin M) :
    ev331 U₀ τ Z₀ (edge333 P b f₀ s j.succ) =
      (τ w)^(p j).val * ev331 U₀ τ z (edge333 P b f₀ s j.succ) := by
  rw [edge333,insert331,insert331,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_X']
  change τ (rotate659 P b w η p c (pulse290 P b s j.succ)) *
    z (some (pulse290 P b s j.succ)) = _ * z (some (pulse290 P b s j.succ))
  have he : rotate659 P b w η p c (pulse290 P b s j.succ) = w^(p j).val := by
    change rotate659 P b w η p c (.inl ⟨s,j.succ,none⟩) = _
    simp only [rotate659,Fin.cases_succ]
  rw [he,map_pow]

theorem head659 (s : D) : ev331 U₀ τ Z₀ (edge333 P b f₀ s 0) =
    ev331 U₀ τ z (edge333 P b f₀ s 0) := by
  rw [edge333,insert331,insert331,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_X']
  change τ (rotate659 P b w η p c (.inl ⟨s,0,none⟩)) * z (some (pulse290 P b s 0)) =
    z (some (pulse290 P b s 0))
  simp [rotate659]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rotate659
#print axioms Erdos366.Skeleton.Neutral.finite659
#print axioms Erdos366.Skeleton.Neutral.shell659
#print axioms Erdos366.Skeleton.Neutral.radius659
#print axioms Erdos366.Skeleton.Neutral.noise659
#print axioms Erdos366.Skeleton.Neutral.edge659
#print axioms Erdos366.Skeleton.Neutral.head659
