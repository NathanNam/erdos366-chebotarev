import SK966End
import SK968End
import SK969End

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


open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs
variable {K D : Type} [Field K] [NumberField K] {v : FinPlace K} [Fintype D]
    {κ : ℝ} {L : ScaledModel v κ} (I : Sector)
    {X : L.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    (A : ∀ j, Env (X j)) {N : ℕ}
set_option maxHeartbeats 18500000
set_option maxRecDepth 62000


theorem cascade970 [WindowLaws L] [Bose]
    (l : Fin (N+1) → D → ℝ) (R r₀ F B C : ℝ)
    (hi : ∀ k : Fin N, Function.Injective (l k.succ))
    (hr : 0 < R) (h₀ : 0 < r₀) (hf : 0 ≤ F) (hb : F ≤ B)
    (hB : R * Fintype.card D / r₀ ≤ B) (hR : R ≤ B*r₀)
    (horder : ∀ i, StrictMono fun k => l k i) (hl : ∀ k i, 2*r₀ ≤ l k i) :
    ∀ᶠ S : ℝ in atTop,
    ∀ θ H : ℝ, (N:ℝ)*S + F ≤ θ → θ ≤ C*S → S^2 - C*S ≤ H →
    ∀ δ : Fin (N+1) → D → ℝ, (∀ k i, |δ k i| ≤ B*r₀) →
    ∀ h : Fin N → D → ℝ, (∀ k i, h k i ≤ clock967 θ S k.castSucc + (B-F)) →
    let a := bed967 (N:=N) θ S F
    let T := drop967 (N:=N) θ S H
    ∀ (base : Read L.series A)
    (z : Fin (N+1) → D → ∀ j, X j → L.R j)
    (x : Fin N → D → ∀ j, X j → L.R j)
    (M : Fin N → L.I → Matrix D D L.B),
    (∀ k i, ∀ᶠ j in L.U, (A j).Typed (Cut.full I).I (z k i j)) →
    (∀ k i, ∀ᶠ j in L.U, (A j).Typed (Cut.full I).I (x k i j)) →
    (∀ k, ∀ᶠ m in L.u, ∀ t i, (L.lab m).av (M k m t i) ≤
      exp (-(safe936 ((coeff962 l δ T) k.succ) R t i/L.b m))) →
    (∀ k : Fin N, ∀ᶠ j in L.U, ∀ t s, z k.castSucc t j s = x k t j s +
      ∑ i, L.red j (M k j.1 t i) * z k.succ i j s) →
    (demand944 (Cut.full I) A (z (Fin.last N)) (fun _ => rise 0 (a (Fin.last N)) (Set.Ici r₀)) ≤ base) →
    (∀ k : Fin N, demand944 (Cut.full I) A (x k)
      (supplied939 (l k.castSucc) (l k.succ) (h k) ((coeff962 l δ T) k.succ)
        R r₀ (a k.castSucc) (a k.succ)) ≤ base) →
    (base ⊔ demand944 (Cut.full I) A (z 0)
      (fun i r => max 0 (H - coeff962 l δ T 0 i/r))).UB base
      (Asymptotic.const L.U (I.mass * (Fintype.card D *
        ((2:ℝ) * ((N+1:ℕ):ℝ) * (4*(4*B)^2/S)) - ∑ k, ∑ i, δ k i/l k i)) +
      ∑ i, toll L I (baseline952 H (fun k => height961 h a k i) (fun k => T k*l k i))) := by
  filter_upwards [scales969 C B hf hb N,uniform968 l h₀ (hf.trans hb) hR hl]
    with S hscale hu θ H ht hc hh δ hd h hh' a T base z x M hz hx hm he htail hsup
  obtain ⟨hp,hstep,hhead⟩ := hscale θ H ht hc hh
  obtain ⟨hS,hsep⟩ := hu
  obtain ⟨hw₀,hw,hg⟩ := hsep δ hd θ H hstep hhead
  obtain ⟨ha,hT⟩ := margins967 hf (by linarith only [hf,hb,hS] : 0 ≤ S) ht hstep
  exact joint966 I A base z x hz hx l δ h a T R r₀ H B S hi hr h₀ hp ha
    (tops969 h hf hh') hB (gaps967 hf hb) hd hR hS hT (fun k => step967 k) horder
    (fun k i => (show r₀ ≤ 2*r₀ by linarith only [h₀]).trans (hl k i))
    hw₀ hw hg M hm he htail hsup

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cascade970
