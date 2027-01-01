import SK452End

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
variable {F : Type} [Field F] {K X J : Type} [Field K] {A : Env X} {N m : ℕ}
    (P : WindowPrice.Mux K A J (Fin 2) N) (b : ℝ)
    (w : F) (i k : Fin 2) (p : Fin N → Fin (2*(m+1)))
local notation "ν₀" => Var (P.Assign b) P.Term
set_option maxHeartbeats 8900000

variable [CharZero F] [IsAlgClosed F] [Fintype J] (ι : K →+* F)
    (τ : F →+* ℂ) (z : Option (Var (P.Assign b) P.Term) → ℂ)
local notation "U₀" => noise298 P b
local notation "f₀" => ins331 (F:=F) U₀
local notation "V₀" => aux342 P b F

def spin453 (q : Option (Var (P.Assign b) P.Term)) : ℂ :=
  τ (lift209 (phase452 P b w i k p) q) * z q

local notation "Z₀" => spin453 P b w i k p τ z

omit [CharZero F] [IsAlgClosed F] [Fintype J] in
theorem edge453 (s : Fin 2) (j : Fin N) :
    ev331 U₀ τ Z₀ (edge333 P b f₀ s j.succ) =
    (τ w)^(p j).val * ev331 U₀ τ z (edge333 P b f₀ s j.succ) := by
  rw [edge333,insert331,insert331,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_X']
  change τ (phase452 P b w i k p (pulse290 P b s j.succ)) * z (some (pulse290 P b s j.succ)) = _ * z (some (pulse290 P b s j.succ))
  rw [pulse452,map_pow]

theorem signal453 (H : ℝ) (s : Fin 2) (j : Fin N) (x : P.Assign b)
    (hs : ∀ c : P.Piece s, c = P.core s) (hd : (P.win s).d = 1) (q : ℂ) :
    q * ev331 U₀ τ Z₀ (local333 P b (P.rig ι 1 H true b) f₀ x s j.castSucc) =
    perturb296 (q * τ (ι ((slot430 P b s j x).1 : K)))
      (q * (z (some (.inl ⟨s,j.castSucc,some (P.core s)⟩)) *
        τ (Seed.value F (slot430 P b s j x).2))) (![i,k] s) := by
  rw [live445 P b ι τ Z₀ H s j x hs hd]
  simp only [spin453,lift209,Option.elim_some,live452,mul_assoc]
  exact perturb452 _ τ _ _ _

theorem terminal453 (H : ℝ) (s : Fin 2) (x : P.Assign b)
    (hs : ∀ c : P.Piece s, c = P.core s) (hd : (P.win s).d = 1) :
    ev331 U₀ τ Z₀ (local333 P b (P.rig ι 1 H true b) f₀ x s (Fin.last N)) =
      z (some (.inl ⟨s,Fin.last N,some (P.core s)⟩)) *
      τ (Seed.value F (x.2 ⟨s,Fin.last N,P.core s⟩)) := by
  rw [local333, Finset.sum_eq_single (P.core s) (fun c _ hc => (hc (hs c)).elim) (by simp)]
  rw [map_add, map_mul, insert331, insert331,insert331,MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X', Function.comp_apply, MvPolynomial.eval₂Hom_C]
  simp [WindowPrice.Mux.rig, WindowPrice.Mux.coefficient, WindowPrice.Mux.carrier, hd,
    spin453,lift209,tail452]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.spin453
#print axioms Erdos366.Skeleton.Neutral.edge453
#print axioms Erdos366.Skeleton.Neutral.signal453
#print axioms Erdos366.Skeleton.Neutral.terminal453
