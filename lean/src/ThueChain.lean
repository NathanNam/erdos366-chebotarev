import ThueGain

namespace Thue366
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

/-- Each row contains H,p,q packed in base 2^128. -/
def item (r s L H p q : ℤ) : Bool :=
  decide (0≤L ∧ 0<p ∧ p<q ∧ (H<q ∨ |form r s p q|≠1) ∧ Int.gcd q p=1 ∧
    2*q<gain r s*L^2 ∧ 2* |form r s p q| * H < gain r s*q^2 ∧ (2*r≤s → 3*p≤q))

def base : ℕ := 2^128

def chain (r s L : ℤ) : List ℕ → Bool
  | [] => decide (2^52<L)
  | w::ws =>
     let H : ℤ := ↑(w/(base^2))
     item r s L H ((w/base)%base) (w%base) && chain r s (H+1) ws

def Excluded (r s : ℤ) : Prop :=
  ∀ {x y : ℤ}, 0<r → 0≤x → x≤y → 65≤y → y≤2^52 → |form r s x y|=1 → False

theorem chain_sound {r s L : ℤ} {ws : List ℕ} (h : chain r s L ws=true)
    {x y : ℤ} (hr : 0<r) (hx : 0≤x) (hxy : x≤y) (hy : 65≤y) (hi : y≤2^52)
    (hf : |form r s x y|=1) (hl : L≤y) : False := by
  induction ws generalizing L with
  | nil => simp only [chain,decide_eq_true_eq] at h;omega
  | cons w ws ih =>
    simp only [chain,Bool.and_eq_true,item,decide_eq_true_eq] at h
    rcases le_or_gt y (↑(w/(base^2)):ℤ) with he|he
    · exact forbid hr hx (by omega) hxy hf hl he h.1
    · exact ih h.2 (by omega)

abbrev Coeff := ℤ × ℤ
abbrev Table := List (List ℕ)

def matchRows : List Coeff → Table → Bool
  | [], [] => true
  | (r,s)::ls,ws::rest => chain r s 65 ws && matchRows ls rest
  | _,_ => false

theorem checked {rows : Table} {cs : List Coeff} (h : matchRows cs rows=true)
    {r s : ℤ} (hmem : (r,s) ∈ cs) : Excluded r s := by
  induction cs generalizing rows with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨u,v⟩ := a
    cases rows with
    | nil => contradiction
    | cons w ws =>
      simp only [matchRows,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hmem with he|he
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact fun {x y} hr hx hxy hy hi hf => chain_sound h.1 hr hx hxy hy hi hf hy
      · exact ih h.2 he

end Thue366
#print axioms Thue366.chain_sound
#print axioms Thue366.checked
