import ThueChain

namespace Thue366
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

def units : List Coeff :=
  [(-2,-1),(-1,-2),(-1,-1),(-1,0),(-1,1),(0,-1),
   (0,1),(1,-1),(1,0),(1,1),(1,2),(2,1)]

theorem unit_mem {e f : ℤ} (h : e^2-e*f+f^2=1 ∨ e^2-e*f+f^2=3) :
    (e,f) ∈ units := by
  have h1 : e^2-e*f+f^2≤3 := by omega
  have e1 : e^2≤4 := by nlinarith only [h1,sq_nonneg (2*f-e)]
  have f1 : f^2≤4 := by nlinarith only [h1,sq_nonneg (2*e-f)]
  have el : -2≤e := by nlinarith
  have eh : e≤2 := by nlinarith
  have fl : -2≤f := by nlinarith
  have fh : f≤2 := by nlinarith
  interval_cases e <;> interval_cases f <;> first | decide | norm_num at h

def makePair (a b : ℤ) (w : Coeff) : Coeff :=
  let A := a^2-b^2
  let B := 2*a*b-b^2
  (w.1*A-w.2*B,-w.1*B-w.2*A+w.2*B)

def keep (z : Coeff) : Bool :=
  decide (0<z.1 ∧ -z.1≤2*z.2 ∧ ¬ (3:ℤ) ∣ z.1 ∧ Int.gcd z.1 z.2=1)

def pairs (a b : ℤ) : List Coeff :=
  let t := a^2-a*b+b^2
  if 1<t ∧ t≤8192 ∧ ¬(2:ℤ) ∣ t then
    (units.map (makePair a b)).filter keep
  else []

def grid (b : ℕ) := (List.range (b+1)).flatMap (fun (a : ℕ) => pairs (a:ℤ) (b:ℤ))

theorem grid_mem {a b e f r s : ℤ}
    (ha : 0≤a) (hab : a≤b)
    (ht : 1<a^2-a*b+b^2) (hb : a^2-a*b+b^2≤8192) (ho : ¬ (2:ℤ) ∣ a^2-a*b+b^2)
    (hef : e^2-e*f+f^2=1 ∨ e^2-e*f+f^2=3)
    (hr : 0<r) (hs : -r≤2*s) (hn : ¬ (3:ℤ) ∣ r) (hg : Int.gcd r s=1)
    (hm : r=e*(a^2-b^2)-f*(2*a*b-b^2))
    (hk : s= -e*(2*a*b-b^2)-f*(a^2-b^2)+f*(2*a*b-b^2)) :
    (r,s) ∈ grid b.toNat := by
  apply List.mem_flatMap.mpr
  refine ⟨a.toNat,List.mem_range.mpr (show a.toNat < b.toNat+1 by omega),?_⟩
  have : 0≤b := by omega
  rw [Int.toNat_of_nonneg ha,Int.toNat_of_nonneg this]
  simp only [pairs,ite_eq_left (show 1<a^2-a*b+b^2 ∧ a^2-a*b+b^2≤8192 ∧
    ¬(2:ℤ) ∣ a^2-a*b+b^2 from ⟨ht,hb,ho⟩),List.mem_filter,List.mem_map]
  refine ⟨⟨(e,f),unit_mem hef,?_⟩,?_⟩
  · exact Prod.ext hm.symm hk.symm
  · exact decide_eq_true ⟨hr,hs,hn,hg⟩

def Covered (l h : ℕ) : Prop :=
  ∀ b, l≤b → b<h → ∀ {r s : ℤ}, (r,s) ∈ grid b → Excluded r s

theorem one {b : ℕ} (rows : Table) (h : matchRows (grid b) rows=true) :
    Covered b (b+1) := by
  intro z hl hh
  rw [show z=b by omega]
  exact fun hm => checked h hm

theorem join {a b c : ℕ} (h : Covered a b) (g : Covered b c) : Covered a c := by
  intro z hl hh
  rcases lt_or_ge z b with hv|hv
  · exact h z hl hv
  · exact g z hv hh

end Thue366
#print axioms Thue366.unit_mem
#print axioms Thue366.grid_mem
#print axioms Thue366.one
#print axioms Thue366.join
