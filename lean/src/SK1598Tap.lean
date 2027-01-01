import SK1541End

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


open WindowPrice
open scoped NumberField

variable {out : Sector} {tag : L → Sector} (u : Piece E L G out tag)

def coding1598 : Tap E u.env :=
  ⟨.full u.env.typed_exists.choose, (code1541 (E := E) u.Ω).choose,
    u.env.typed_exists.choose_spec.post _, 0⟩

def sharpPiece1598 : Piece E L G out tag :=
  {u with taps := u.taps + Test.tap (coding1598 u) 0
          only := (Test.all_add _ _ _).mpr ⟨u.only,Test.all_tap _ _ _⟩}

variable (p : Plan d G)

def separated1598 : Plan d G :=
  {p with pkt := fun a c => sharpPiece1598 (p.pkt a c)}

omit [IsGalois ℚ E] in
theorem extraTap1598 (a : Fin p.A) (c : Alphabet d) :
    tapped d (separated1598 d p) a c =
      tapped d p a c + Test.tap (coding1598 (p.pkt a c)) 0 := by
  have rearrange (A B C D : Test E (p.pkt a c).env) :
      A + B + C + D = A + C + D + B := by
    rw [add_right_comm A B C, add_right_comm (A+C) B D]
  exact rearrange (p.pkt a c).taps (Test.tap (coding1598 (p.pkt a c)) 0)
    (∑ b, Test.tap ⟨.full p.out, (p.pkt a c).value b, (p.pkt a c).typed b, 0⟩ 0)
    (∑ l, ∑ b, Test.tap ⟨.full (p.tag l), (p.pkt a c).leaf l b, (p.pkt a c).ht l b, 0⟩ 0)

omit [IsGalois ℚ E] in
theorem separates1598 : separates d (separated1598 d p) := by
  intro a
  change Fin p.A at a
  intro c z w h
  change (p.pkt a c).Ω at z w
  have mem : (.tap (coding1598 (p.pkt a c)), (0:ℝ)) ∈ tapped d (separated1598 d p) a c := by
    rw [extraTap1598 d p a c]
    exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))
  obtain ⟨r,eq⟩ := h _ _ mem
  change (code1541 (E := E) (p.pkt a c).Ω).choose z -
    (code1541 (E := E) (p.pkt a c).Ω).choose w = ((0:ℕ) : 𝓞 E)*r at eq
  rw [Nat.cast_zero,zero_mul,sub_eq_zero] at eq
  exact (code1541 (E := E) (p.pkt a c).Ω).choose_spec eq

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.coding1598
#print axioms Erdos366.Skeleton.Neutral.sharpPiece1598
#print axioms Erdos366.Skeleton.Neutral.separated1598
#print axioms Erdos366.Skeleton.Neutral.extraTap1598
#print axioms Erdos366.Skeleton.Neutral.separates1598
