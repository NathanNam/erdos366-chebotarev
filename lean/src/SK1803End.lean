import SK1802End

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


open Erdos366.QuotientTerm Erdos366.RawPacket
open Erdos366.ShadowAngles (ambient)
open WindowPrice Global366.GainLink.Packet
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000
variable (sys : System E) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (cap : ℝ) (Z : ScaledModel sys.v₀ 0) (C : ℝ) (shape : Tree L Unit)
local notation "Y₀" => Extra (Padded d)
local notation "D₀" => blank1593 d Y₀

theorem patch1803 (current : ↥(D₀).positiveMass → Labels E L)
    (q : ∀ G : ℕ, Plan d G) (geo : geometry d q)
    (live : ∀ᶠ G : ℕ in atTop, ∃ (r : Run1530 D₀ sys p₀ pr cap Z C shape current G)
      (t : List (Move1493Wide D₀ G cap)) (j : Fin (G^2)),
      layoutRun1782 D₀ sys p₀ pr cap Z C shape current r ∧ t.length < G ∧
      q G = separated1598 d (retain1595 d Y₀
        (schedule1530 D₀ sys p₀ pr cap Z C shape current r t j).p)) :
    ∃ u : ∀ G : ℕ, Appendix1784 d (q G),
      (∀ᶠ G : ℕ in atTop, let p := augment1784 d (q G) (u G); jetSupply d (first d p) p.κ₀ (own d p) (currentOnly d p)) ∧
      ∀ k : ℕ, ∀ᶠ G : ℕ in atTop, ∃ e : ℝ,
        cheap1785 d (q G) (u G) sys.C sys.v₀ 0 e ∧
        (Fintype.card (Current d):ℝ) * e / ((batch G:ℝ) * (q G).out.mass) ≤ tiny k G ∧
        (Fintype.card (Alphabet d):ℝ) * e / ((batch G:ℝ) * (q G).out.mass) ≤ tiny k G := by
  obtain ⟨_,_,_,bands⟩ := geo.1
  let ok := fun (G : ℕ) (U : Appendix1784 d (q G)) =>
    (let p := augment1784 d (q G) U; jetSupply d (first d p) p.κ₀ (own d p) (currentOnly d p)) ∧
    ∃ t : Tree L Unit, depth t ≤ depth shape ∧
      Erdos366.RawPacket.Centered (Erdos366.ShadowGate.radius G) (rootSector t) ∧
      (rootSector t).mass ≤ (q G).out.mass ∧
      cheap1785 d (q G) U sys.C sys.v₀ 0 (amount1787 E t G)
  have existsU : ∀ᶠ G : ℕ in atTop, ∃ U, ok G U := by
    filter_upwards [live,bands,Erdos366.UniformStep.log_large 1,eventually_ge_atTop (40*depth shape)]
      with G steps band hg hd
    obtain ⟨r,t,j,layout,ht,eq⟩ := steps
    have hc := band.1
    unfold ok
    rw [eq] at hc ⊢
    obtain ⟨U,pay,jets⟩ := install1802 d sys p₀ pr cap Z C shape current r layout t ht j hg hd hc
    exact ⟨U,jets,r.tree,r.dep.le,r.centered,le_rfl,pay⟩
  let u := fun G => if h : ∃ U, ok G U then h.choose else
    (⟨fun _ _ => 0,fun _ _ => Test.all_zero _,fun _ _ => rfl⟩ : Appendix1784 d (q G))
  have good : ∀ᶠ G : ℕ in atTop, ok G (u G) := by
    filter_upwards [existsU] with G h
    unfold u
    rw [dite_eq_left h]
    exact h.choose_spec
  refine ⟨u,good.mono (fun _ h => h.1),?_⟩
  intro k
  filter_upwards [good,small1787 E shape (Fintype.card (Current d)) k,
    small1787 E shape (Fintype.card (Alphabet d)) k] with G data firstBound allBound
  obtain ⟨t,dep,cent,mass,pay⟩ := data.2
  exact ⟨_,pay,firstBound t dep cent _ mass,allBound t dep cent _ mass⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.patch1803
