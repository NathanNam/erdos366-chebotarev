import SK1799End
import SK1795End
import SK1785End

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


open WindowPrice Erdos366.QuotientTerm
open scoped NumberField
set_option maxHeartbeats 1500000
set_option maxRecDepth 16500
variable {δ : 𝓞 E} {I : Sector} {t : Tree L Unit} (p : Plan d G)
omit [IsGalois ℚ E]

theorem add1800 (sys : System E) {e : ℝ} (U : Appendix1784 d p)
    (pay : ∀ a c, paid1799 (p.pkt a c) (U.extra a c) e) :
    cheap1785 d p U sys.C sys.v₀ 0 e := by
  intro a c Y _ _ B g loc T ht
  apply pay a c loc sys.C_transfer T
  intro Z
  refine le_trans ?_ (ht Z)
  unfold tapped
  rw [map_add,map_add,Test.read_add,Test.read_add]
  exact le_trans le_sup_left le_sup_left

theorem compose1800 (sys : System E) (e : ℝ) (he : 0 ≤ e)
    (cell : ∀ (_a : Fin p.A) (_i : ↥d.positiveMass), Cell1504 G δ p.tag I t)
    (ok : ∀ (a : Fin p.A) (i : ↥d.positiveMass),
      let z := p.pkt a (.inl (.inl i))
      ∃ U : Test E z.env, U.Taps ∧ paid1799 z U e ∧ coupled1799 z (cell a i) U) :
    ∃ U : Appendix1784 d p, cheap1785 d p U sys.C sys.v₀ 0 e ∧
      ∀ (a : Fin p.A) (i : ↥d.positiveMass), linked1795 d (cell a i) (augment1784 d p U) a i := by
  choose u tu pu cu using ok
  let v : ∀ a c, Test E (p.pkt a c).env := fun a c => by
    rcases c with (i|j)|k
    · exact u a i
    · exact 0
    · exact 0
  have tv : ∀ a c, (v a c).Taps := by
    intro a c
    rcases c with (i|j)|k
    · exact tu a i
    · exact Test.all_zero _
    · exact Test.all_zero _
  let U : Appendix1784 d p := ⟨v,tv,fun _ _ => rfl⟩
  refine ⟨U,add1800 d p sys U ?_,?_⟩
  · intro a c
    rcases c with (i|j)|k
    · exact pu a i
    · exact vacant1799 _ he
    · exact vacant1799 _ he
  · intro a i
    obtain ⟨f,loc,leaf,out,V,access,code⟩ := cu a i
    refine ⟨f,loc,leaf,out,V,access,?_⟩
    intro v₀ κ Z s W y h
    exact code Z s W y (extra1791 d p a Z s (.inl (.inl i)) U y h)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.add1800
#print axioms Erdos366.Skeleton.Neutral.compose1800
