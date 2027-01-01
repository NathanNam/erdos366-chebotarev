import DMapCheck

/-! Universal comparison only for admissible data. -/
namespace Erdos366.GraphFit
open Erdos366.DMap
open Global366 Global366.SlotEnergy Global366.SlotEnergy.Component
open Global366.SlotEnergy.Component.Joint
open Global366.SlotEnergy.Component.OpenRange
open Global366.GainLink Global366.GainLink.Packet
open Global366.RealLocal Global366.SymStep
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith NumberField
open Profile366 Weighted93 Read366 Fontaine93 Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 15000

open Erdos366.DMapCheck Filter
open scoped Topology ComplexConjugate

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F]
  {x y : F} {T : Family F} {n : ℕ}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L]


/-- Includes the source field and test hypotheses. The bound is needed
only up to η at every padding if the fit is produced separately. -/
def GraphValid (η : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], Imaginary K →
    ∀ x y : K, Nonrational x y → ∀ T : Family K, Wdata x y T → SlotStable x y T →
    ∀ n : ℕ, 0 < n → Even n →
    ∀ (P S L : Type) [Fintype P] [Fintype S] [Fintype L]
      (d : Presentation x y P S L n), d.Regular →
    ∀ Y : System K (Module.finrank ℚ K) n, d.ExactFamily Y T →
    ∀ g : Padding d, GraphAt d Y T g η

def FitValid (ρ : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], Imaginary K →
    ∀ x y : K, Nonrational x y → ∀ T : Family K, Wdata x y T → SlotStable x y T →
    ∀ n : ℕ, 0 < n → Even n →
    ∀ (P S L : Type) [Fintype P] [Fintype S] [Fintype L]
      (d : Presentation x y P S L n), d.Regular → Fit d T ρ

theorem select_fit {ρ : ℝ} (hfit : FitValid ρ) : OnWindow False ρ 0 := by
  intro a hw
  have ha := window_size hw
  obtain ⟨R,hr,M,hM,E,ff,nf,gf,f,z,u,hl,V,hv,k,w,v,hk,he,hb,hm,_⟩ :=
    feasible ha (show 0 < a-1 by omega) (.inr (by omega)) (show (0:ℝ)<0.000001 by norm_num)
  refine ⟨R,hr,M,hM,E,ff,nf,gf,f,z,u,hl,V,hv,k,w,hk,he,fun i => ?_,hm⟩
  obtain ⟨P,S,L,fp,fs,fl,d,hreg,herr,Y,hy,_⟩ := hb i
  refine ⟨P,S,L,fp,fs,fl,d,hreg,herr,Y,hy,fun st => ?_⟩
  obtain ⟨g,hg⟩ := hfit E (cover_imaginary (lifts_zeta hl)) _ _ (nr_lifts hr hl i) _
    (hv.allowed i).1 st k hk he P S L d hreg
  exact ⟨g,hg,fun hb => hb.elim⟩

theorem attach_graph {ρ η : ℝ} (h : OnWindow False ρ 0) (hg : GraphValid η) :
    OnWindow True ρ η := by
  intro a hw
  obtain ⟨R,hr,M,hM,E,ff,nf,gf,f,z,u,hl,V,hv,k,w,hk,he,hp,hm⟩ := h a hw
  refine ⟨R,hr,M,hM,E,ff,nf,gf,f,z,u,hl,V,hv,k,w,hk,he,fun i => ?_,hm⟩
  obtain ⟨P,S,L,fp,fs,fl,d,hreg,herr,Y,hy,hs⟩ := hp i
  refine ⟨P,S,L,fp,fs,fl,d,hreg,herr,Y,hy,fun st => ?_⟩
  obtain ⟨g,hfit,_⟩ := hs st
  exact ⟨g,hfit,fun _ => hg E (cover_imaginary (lifts_zeta hl)) _ _ (nr_lifts hr hl i) _
    (hv.allowed i).1 st k hk he P S L d hreg Y hy g⟩

theorem one_of_valid {ρ η : ℝ} (h : OnWindow False ρ 0) (hg : GraphValid η)
    (ht : ρ + η ≤ 0.000010) : OneD := by
  intro a hw
  obtain ⟨R,hr,M,hM,E,ff,nf,gf,f,z,u,hl,V,hv,k,w,hk,he,hp,hm⟩ := attach_graph h hg a hw
  choose v hv1 hv2 using fun i => record_of_pad hk (hp i)
  exact ⟨R,hr,M,hM,E,ff,nf,gf,f,z,u,hl,V,hv,k,w,v,hk,he,hv1,hm,
    mean_le (by norm_num) fun i st => (hv2 i st).trans ht⟩

theorem trace_of_valid (hf : FitBatch) (hg : GraphValid 0.000005) : TraceGoal :=
  trace_of_oneD (one_of_valid hf hg (by norm_num))

end
end Erdos366.GraphFit

#print axioms Erdos366.GraphFit.select_fit
#print axioms Erdos366.GraphFit.attach_graph
#print axioms Erdos366.GraphFit.one_of_valid
#print axioms Erdos366.GraphFit.trace_of_valid
