import Appendix
namespace VenezianoEndpoints
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def recurrenceD (L l p r : ℝ) : ℝ :=
  let N:=l+2*L+1
  N*((4*L-6)*r+l-2*L+6)-2*(p+1-r)*(2*(p+1-r)+2*N*r+5-4*L)
def recurrenceDen (l p : ℝ) : ℝ := 4*p*(p+l+7/2)

/-- Eq.80: the last-but-one row is positive on the entire physical range. -/
theorem last_but_one_positive (L l r : ℝ) (hL : 2≤L) (hl : 0≤l)
    (hr : 2≤r) (hrL : r≤L) : 0<recurrenceD L l (L-1) r := by
  let a:=r-2; let b:=L-r; let c:=l
  have ha : 0≤a := by dsimp [a]; linarith
  have hb : 0≤b := by dsimp [b]; linarith
  have hc : 0≤c := hl
  have hL' : L=a+b+2 := by dsimp [a,b]; ring
  have hr' : r=a+2 := by dsimp [a]; ring
  have hl' : l=c := rfl
  rw [hL',hr',hl']
  have e : recurrenceD (a+b+2) c (a+b+2-1) (a+2) = a*(a*(8*a + 8*b + 4*c + 36) + 20*b + 10*c + 52) + 8*b + c*(c + 11) + 30 := by unfold recurrenceD; dsimp only; ring
  rw [e]
  positivity

theorem last_row_positive (L l r : ℝ) (hl : 0≤l)
    (hr : 3≤r) (hrL : r≤L+1) : 0<recurrenceD L l L r := by
  let a:=r-3; let b:=L+1-r; let c:=l
  have ha : 0≤a := by dsimp [a]; linarith
  have hb : 0≤b := by dsimp [b]; linarith
  have hc : 0≤c := hl
  have hL' : L=a+b+2 := by dsimp [a,b]; ring
  have hr' : r=a+3 := by dsimp [a]; ring
  have hl' : l=c := rfl
  rw [hL',hr',hl']
  have e : recurrenceD (a+b+2) c (a+b+2) (a+3) = a*(a*(8*a + 8*b + 4*c + 44) + 28*b + 14*c + 76) + 12*b + c*(c + 13) + 40 := by unfold recurrenceD; dsimp only; ring
  rw [e]
  positivity

theorem recurrenceD_antitone (L l p q r : ℝ) (hL : 0≤L) (hl : 0≤l)
    (hr : 2≤r) (hrp : r≤p+1) (hpq : p≤q) :
    recurrenceD L l q r ≤ recurrenceD L l p r := by
  let A := 2*(l+2*L+1)*r+5-4*L
  have hA : 0≤A := by
    dsimp [A]
    nlinarith [mul_nonneg (show 0≤r-2 by linarith) (show 0≤l+2*L+1 by linarith)]
  have h1 : 0≤p+1-r := by linarith
  have h2 : 0≤q+1-r := by linarith
  have hx : (p+1-r)*(2*(p+1-r)+A) ≤ (q+1-r)*(2*(q+1-r)+A) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) h2
  unfold recurrenceD
  dsimp [A] at hx ⊢
  nlinarith

theorem recurrence_pre_last_positive (L l p r : ℝ) (hL : 2≤L) (hl : 0≤l)
    (hr : 2≤r) (hrp : r≤p+1) (hp : p≤L-1) :
    0<recurrenceD L l p r :=
  lt_of_lt_of_le (last_but_one_positive L l r hL hl hr (by linarith))
    (recurrenceD_antitone L l p (L-1) r (by linarith) hl hr hrp hp)

/-- Appendix A.2 Eq.88 numerator inequality. -/
theorem recurrenceD_tail_lower (L l R : ℝ) (hl : 0≤l) (hR : 3≤R)
    (hRL : R≤L) : 2*(l+2*L+1)*R*(R+1)≤recurrenceD L l L (R+1) := by
  let a:=R-3; let b:=L-R; let c:=l
  have ha : 0≤a := by dsimp [a]; linarith
  have hb : 0≤b := by dsimp [b]; linarith
  have hc : 0≤c := hl
  have hL' : L=a+b+3 := by dsimp [a,b]; ring
  have hr' : R=a+3 := by dsimp [a]; ring
  have hl' : l=c := rfl
  rw [hL',hr',hl']
  apply sub_nonneg.mp
  have e : recurrenceD (a+b+3) c (a+b+3) (a+3+1)-2*(c+2*(a+b+3)+1)*(a+3)*(a+3+1) = a*(a*(4*a + 4*b + 2*c + 26) + 16*b + 8*c + 42) + c*(c + 7) := by unfold recurrenceD; dsimp only; ring
  rw [e]
  positivity

/-- Eq.85 coefficient-ratio inequality, squared and with all positive
denominators cleared. Factorial v_R ratios are (2R+2)(2R+1)/((2R)(2R-1));
the expression below checks the exact strict algebraic inequality. -/
theorem cauchy_ratio_cleared (L l R : ℝ) (hl : 0≤l) (hR : 3≤R)
    (hRL : R≤L) :
    4*(2*R+2)*(2*R+1)*(recurrenceD L l (L-1) R)^2*
      recurrenceDen l L*recurrenceDen l (L-2) <
    9*(2*R)*(2*R-1)*recurrenceD L l L (R+1)*
      recurrenceD L l (L-2) (R-1)*(recurrenceDen l (L-1))^2 := by
  let a:=R-3; let b:=L-R; let c:=l
  have ha : 0≤a := by dsimp [a]; linarith
  have hb : 0≤b := by dsimp [b]; linarith
  have hc : 0≤c := hl
  have hL' : L=a+b+3 := by dsimp [a,b]; ring
  have hr' : R=a+3 := by dsimp [a]; ring
  have hl' : l=c := rfl
  rw [hL',hr',hl']
  apply sub_pos.mp
  have e : 9*(2*(a+3))*(2*(a+3)-1)*recurrenceD (a+b+3) c (a+b+3) (a+3+1)*recurrenceD (a+b+3) c (a+b+3-2) (a+3-1)*(recurrenceDen c (a+b+3-1))^2 - 4*(2*(a+3)+2)*(2*(a+3)+1)*(recurrenceD (a+b+3) c (a+b+3-1) (a+3))^2*recurrenceDen c (a+b+3)*recurrenceDen c (a+b+3-2) = a*(a*(a*(a*(a*(a*(a*(a*(a*(a*(a*(20480*a + 122880*b + 61440*c + 694272) + b*(307200*b + 307200*c + 3735552) + c*(66560*c + 1796096) + 10559488) + b*(b*(409600*b + 614400*c + 8263680) + c*(266240*c + 7976960) + 50462720) + c*(c*(30720*c + 1657344) + 23374848) + 95333376) + b*(b*(b*(307200*b + 614400*c + 9584640) + c*(399360*c + 13946880) + 97584128) + c*(c*(92160*c + 5840896) + 91161600) + 399802368) + c*(c*(c*(5120*c + 649728) + 18267648) + 179042304) + 569591040) + b*(b*(b*(b*(122880*b + 307200*c + 6113280) + c*(266240*c + 11939840) + 96899072) + c*(c*(92160*c + 7583744) + 137255936) + 665353728) + c*(c*(c*(10240*c + 1721344) + 55939072) + 603977728) + 2064112128) + c*(c*(c*(96768*c + 6070784) + 117657856) + 898688256) + 2376501120) + b*(b*(b*(b*(b*(20480*b + 61440*c + 2015232) + c*(66560*c + 4966400) + 51427328) + c*(c*(30720*c + 4279296) + 98546688) + 553857024) + c*(c*(c*(5120*c + 1506304) + 61702400) + 767510016) + 2896221184) + c*(c*(c*(183296*c + 13968384) + 307160064) + 2570193664) + 7293233664) + c*(c*(c*(c*(2560*c + 809536) + 32990080) + 492042624) + 3113266560) + 7118221696) + b*(b*(b*(b*(b*(264192*b + 792576*c + 13537280) + c*(884224*c + 33097728) + 237471744) + c*(c*(447488*c + 28701184) + 449385984) + 1964470272) + c*(c*(c*(96768*c + 10450432) + 280505728) + 2682116608) + 8393088768) + c*(c*(c*(c*(5120*c + 1392384) + 64293376) + 1066479104) + 7345859200) + 18007686144) + c*(c*(c*(c*(32384*c + 3900960) + 115412544) + 1403133760) + 7630854336) + 15484012800) + b*(b*(b*(b*(b*(1328128*b + c*(5120*c + 4020224) + 47775744) + c*(c*(12800*c + 4713216) + 116941312) + 652829952) + c*(c*(c*(10240*c + 2660352) + 103679488) + 1231191552) + 4457777664) + c*(c*(c*(c*(2560*c + 694400) + 39736448) + 777281472) + 6057057152) + 16355270656) + c*(c*(c*(c*(55168*c + 5780928) + 183441024) + 2430735040) + 14300150848) + 31113649536) + c*(c*(c*(c*(c*(320*c + 173696) + 11866256) + 271510080) + 2785013968) + 13329405952) + 24427152512) + b*(b*(b*(b*(b*(3276288*b + c*(43008*c + 10129920) + 94119424) + c*(c*(107520*c + 12800640) + 233632000) + 1079719296) + c*(c*(c*(87296*c + 8184064) + 216188800) + 2055938944) + 6412947456) + c*(c*(c*(c*(23424*c + 2478592) + 88860544) + 1338138912) + 8800373696) + 21081848064) + c*(c*(c*(c*(c*(640*c + 239296) + 14126720) + 332040576) + 3643675904) + 18770929664) + 36965845888) + c*(c*(c*(c*(c*(2528*c + 509088) + 23538040) + 434619632) + 3845297848) + 16438462176) + 27505261824) + b*(b*(b*(b*(b*(4059648*b + c*(124672*c + 13051648) + 100537344) + c*(c*(c*(320*c + 316160) + 18371136) + 257993472) + 1024532608) + c*(c*(c*(c*(640*c + 268096) + 13526656) + 256398080) + 2009369280) + 5551387008) + c*(c*(c*(c*(c*(320*c + 80384) + 4678704) + 115667968) + 1385989616) + 7873338496) + 17104641920) + c*(c*(c*(c*(c*(3776*c + 514048) + 20252240) + 372320224) + 3475914256) + 15975626368) + 28903128576) + c*(c*(c*(c*(c*(7264*c + 869856) + 30228472) + 464613968) + 3595432344) + 13838479200) + 21248980992) + b*(b*(b*(b*(b*(2239488*b + c*(142848*c + 7718400) + 50517504) + c*(c*(c*(1248*c + 374592) + 12726368) + 138664832) + 484146432) + c*(c*(c*(c*(2496*c + 342304) + 11058816) + 155151008) + 1014166272) + 2541644928) + c*(c*(c*(c*(c*(1248*c + 117024) + 4375160) + 79538416) + 776461368) + 3881519200) + 7812493056) + c*(c*(c*(c*(c*(6464*c + 525888) + 15608208) + 236309728) + 1925842640) + 8025109824) + 13495624704) + c*(c*(c*(c*(c*(9856*c + 849280) + 23592224) + 307997504) + 2099399328) + 7289495424) + 10268415360) + b*(b*(b*(b*(b*(331776*b + c*(52992*c + 1366272) + 7299072) + c*(c*(c*(736*c + 142784) + 3022048) + 23948928) + 74151936) + c*(c*(c*(c*(1472*c + 137632) + 3241472) + 33932256) + 183579840) + 432138240) + c*(c*(c*(c*(c*(736*c + 50784) + 1465880) + 21089168) + 172740152) + 779039712) + 1497325824) + c*(c*(c*(c*(c*(2944*c + 192640) + 4877024) + 64794176) + 475978848) + 1829022336) + 2886202368) + c*(c*(c*(c*(c*(6528*c + 398208) + 8901600) + 98961216) + 593541216) + 1853083008) + 2383686144 := by unfold recurrenceD recurrenceDen; dsimp only; ring
  rw [e]
  positivity

#print axioms recurrence_pre_last_positive
#print axioms recurrenceD_tail_lower
#print axioms cauchy_ratio_cleared
end
end VenezianoEndpoints
