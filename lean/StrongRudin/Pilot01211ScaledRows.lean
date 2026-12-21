import StrongRudin.Pilot01211ScaledSieve

/-! Exact small-window sieve receipts for the dilation of the pilot quartet.
Each group fixes one odd multiplier, and includes all eight dilations.
Checks use only modular recurrence, coprimality and the literal signed mask. -/
namespace StrongRudin.Quartet.Pilot01211.ScaledSieve

def tests (m g : Nat) : List (Nat × Nat) :=
  let cases : Array (List (Nat × Nat)) := match m with
  | 5 => #[[(431,353), (389,231), (409,293), (367,99)], [(383,321), (431,392), (197,16), (293,197)], [(251,149), (293,229), (229,157), (409,234)], [(307,146), (347,252), (283,210), (421,334)], [(431,243), (263,55), (233,104), (229,140)], [(409,117), (317,206), (349,104), (283,140)], [(449,46), (347,144), (239,9), (223,23)], [(401,369), (193,96), (389,272), (239,217)]]
  | 7 => #[[(431,29), (263,30), (199,127), (409,368)], [(383,254), (347,270), (313,275), (433,6)], [(349,273), (281,143), (331,56), (223,6)], [(307,267), (211,34), (199,181), (197,21)], [(431,92), (283,161), (389,79), (331,166)], [(257,140), (241,45), (239,107), (367,259)], [(251,159), (353,189), (379,28), (211,140)], [(419,295), (379,214), (337,179), (281,159)]]
  | 9 => #[[(401,256), (347,224), (353,258), (281,97)], [(443,80), (419,161), (283,79), (317,301)], [(449,68), (311,110), (373,217), (313,139)], [(293,98), (263,29), (281,235), (193,148)], [(359,252), (317,57), (307,214), (421,196)], [(383,69), (349,51), (193,163), (373,295)], [(389,17), (409,321), (257,181), (233,70)], [(401,32), (277,105), (251,221), (347,28)]]
  | 11 => #[[(383,101), (263,209), (373,94), (311,168)], [(347,138), (197,40), (379,206), (241,33)], [(337,128), (293,77), (431,317), (379,11)], [(359,37), (269,61), (421,202), (277,10)], [(367,190), (421,330), (223,168), (353,192)], [(293,185), (317,298), (331,71), (281,30)], [(281,106), (257,158), (197,124), (239,129)], [(293,212), (331,136), (257,74), (313,194)]]
  | 13 => #[[(307,128), (211,52), (257,66), (193,80)], [(311,202), (439,31), (193,40), (271,259)], [(367,199), (439,167), (227,163), (331,113)], [(431,66), (419,46), (229,42), (233,95)], [(401,255), (353,280), (373,57), (349,126)], [(409,137), (353,351), (379,127), (257,11)], [(263,26), (277,239), (199,185), (373,94)], [(389,108), (443,376), (439,337), (241,6)]]
  | 15 => #[[(359,254), (229,4), (199,78), (347,66)], [(373,318), (347,33), (439,270), (223,176)], [(383,110), (397,280), (431,225), (251,40)], [(367,156), (443,63), (227,102), (229,1)], [(431,135), (389,347), (257,80), (233,20)], [(409,137), (433,20), (347,11), (263,125)], [(353,41), (283,115), (229,66), (293,189)], [(401,32), (239,53), (307,45), (257,50)]]
  | 17 => #[[(383,200), (193,96), (431,172), (197,171)], [(347,163), (281,2), (197,184), (419,11)], [(353,101), (241,60), (421,203), (233,56)], [(367,37), (409,268), (283,210), (197,92)], [(419,172), (307,84), (223,75), (193,135)], [(257,2), (383,161), (401,296), (241,30)], [(389,122), (397,256), (331,84), (349,323)], [(311,186), (331,239), (359,90), (211,78)]]
  | 19 => #[[(271,102), (401,145), (433,315), (239,1)], [(277,192), (307,9), (311,280), (313,157)], [(367,201), (281,95), (313,209), (311,83)], [(271,161), (443,301), (347,269), (239,60)], [(293,251), (337,96), (307,65), (223,21)], [(383,369), (197,149), (223,129), (229,28)], [(443,172), (397,345), (251,144), (197,184)], [(401,369), (431,117), (277,48), (433,310)]]
  | 21 => #[[(349,36), (311,53), (193,80), (263,168)], [(431,353), (241,207), (251,2), (211,120)], [(443,261), (367,12), (373,303), (239,56)], [(389,276), (229,161), (233,158), (313,135)], [(277,166), (211,48), (397,27), (313,108)], [(277,46), (317,24), (421,8), (227,57)], [(443,365), (389,380), (193,39), (433,193)], [(277,173), (421,6), (199,107), (229,195)]]
  | 23 => #[[(419,410), (211,177), (353,276), (251,168)], [(367,125), (239,229), (449,161), (307,269)], [(353,92), (293,287), (227,99), (337,64)], [(397,228), (257,82), (281,31), (199,182)], [(257,117), (241,53), (223,13), (419,82)], [(347,53), (311,53), (317,206), (229,61)], [(349,67), (439,197), (277,134), (331,261)], [(419,156), (379,171), (389,44), (227,179)]]
  | 25 => #[[(353,344), (271,102), (277,146), (311,187)], [(439,140), (229,161), (257,124), (307,41)], [(383,225), (311,166), (211,174), (233,101)], [(367,362), (379,310), (331,94), (233,134)], [(443,176), (317,104), (307,262), (193,157)], [(331,173), (419,326), (199,115), (449,404)], [(281,106), (409,370), (233,10), (307,231)], [(353,43), (293,262), (229,212), (227,28)]]
  | 27 => #[[(397,190), (433,101), (223,8), (227,9)], [(349,226), (257,159), (199,151), (193,27)], [(449,68), (431,145), (193,18), (233,107)], [(443,114), (271,119), (401,107), (199,175)], [(433,280), (311,40), (269,264), (233,204)], [(397,164), (389,52), (223,150), (271,260)], [(313,208), (419,281), (383,86), (251,160)], [(389,39), (349,231), (449,250), (193,55)]]
  | 29 => #[[(367,199), (199,24), (449,179), (241,120)], [(397,89), (263,90), (439,140), (283,261)], [(281,143), (223,59), (271,5), (433,222)], [(443,45), (241,30), (193,192), (263,45)], [(389,224), (353,8), (269,264), (233,73)], [(331,227), (277,48), (347,184), (197,148)], [(347,9), (307,260), (229,218), (199,174)], [(401,369), (193,96), (431,54), (311,196)]]
  | 31 => #[[(307,93), (311,181), (211,108), (197,177)], [(431,353), (433,84), (257,159), (421,218)], [(331,137), (439,167), (419,205), (293,206)], [(379,310), (347,285), (373,180), (439,235)], [(419,123), (311,285), (271,212), (373,144)], [(359,322), (277,99), (439,303), (251,211)], [(397,382), (313,203), (223,137), (307,101)], [(419,234), (233,85), (281,176), (389,235)]]
  | 33 => #[[(443,80), (277,9), (211,18), (431,74)], [(433,57), (317,301), (257,124), (409,351)], [(421,303), (227,119), (379,77), (211,6)], [(421,122), (331,230), (199,178), (277,210)], [(389,194), (257,101), (397,89), (197,120)], [(359,105), (239,28), (197,100), (401,310)], [(293,146), (239,24), (251,159), (233,35)], [(401,32), (199,89), (353,6), (277,105)]]
  | 35 => #[[(433,166), (353,185), (227,77), (397,143)], [(311,289), (241,12), (389,110), (367,293)], [(251,149), (383,44), (239,80), (337,312)], [(367,330), (379,49), (433,258), (317,36)], [(311,240), (337,322), (257,117), (227,197)], [(347,53), (421,51), (283,215), (239,40)], [(359,234), (353,329), (347,95), (233,12)], [(311,150), (211,82), (353,332), (331,30)]]
  | 37 => #[[(277,156), (409,202), (373,58), (223,174)], [(443,6), (241,207), (197,24), (193,80)], [(331,300), (419,49), (239,5), (379,234)], [(397,102), (263,29), (269,61), (401,18)], [(367,168), (431,135), (401,255), (313,312)], [(419,234), (349,120), (409,170), (197,8)], [(269,227), (233,83), (421,200), (293,217)], [(353,235), (257,48), (269,165), (409,332)]]
  | 39 => #[[(353,41), (281,77), (311,41), (197,14)], [(379,206), (193,191), (307,20), (211,29), (257,14)], [(443,60), (229,31), (331,8), (293,32)], [(431,66), (373,318), (443,45), (199,61)], [(293,195), (313,199), (211,96), (193,115)], [(359,234), (281,247), (233,30), (239,230)], [(349,123), (449,109), (421,157), (293,223)], [(401,32), (227,6), (353,314), (193,96)]]
  | 41 => #[[(271,102), (211,86), (193,54), (331,222)], [(347,163), (421,74), (223,88), (379,2)], [(389,369), (421,330), (443,152), (239,70)], [(443,114), (239,172), (293,284), (257,3)], [(293,110), (349,202), (239,42), (353,316)], [(311,289), (229,61), (373,95), (419,90)], [(383,60), (241,129), (439,197), (193,118)], [(367,168), (223,22), (431,65), (241,143)]]
  | 43 => #[[(367,190), (197,50), (227,174), (223,63)], [(311,204), (409,2), (383,169), (347,33)], [(281,143), (389,144), (353,121), (337,58)], [(389,108), (331,324), (251,226), (293,170)], [(349,282), (311,206), (193,157), (367,38)], [(359,234), (431,135), (389,72), (373,122)], [(233,71), (419,125), (257,204), (281,262)], [(401,369), (379,190), (197,154), (199,181)]]
  | 45 => #[[(431,29), (277,189), (347,269), (313,75)], [(389,250), (233,87), (397,16), (199,180)], [(449,68), (397,143), (421,365), (349,30)], [(367,301), (433,300), (401,107), (281,235)], [(431,92), (307,131), (409,378), (241,106)], [(401,205), (307,58), (211,4), (239,125)], [(431,312), (223,209), (409,270), (311,270)], [(349,273), (211,3), (307,197), (443,108)]]
  | 47 => #[[(431,353), (359,202), (349,85), (271,102)], [(347,138), (397,18), (367,56), (271,51)], [(419,112), (239,214), (197,18), (443,261)], [(331,236), (271,161), (311,78), (241,137)], [(431,243), (313,130), (251,72), (349,17)], [(383,314), (373,195), (307,77), (233,56)], [(419,48), (241,216), (197,64), (421,71)], [(367,14), (257,74), (443,264), (409,332)]]
  | 49 => #[[(383,151), (397,32), (421,76), (257,239)], [(389,91), (433,141), (233,65), (439,31)], [(353,43), (233,121), (421,306), (241,221)], [(373,346), (257,124), (337,295), (193,133)], [(443,418), (313,159), (367,21), (197,118)], [(359,105), (317,24), (227,7), (281,208)], [(389,26), (277,80), (439,197), (337,313)], [(293,45), (373,173), (313,295), (211,15)]]
  | 51 => #[[(397,84), (263,12), (337,127), (283,239)], [(367,230), (307,158), (223,54), (211,46)], [(277,3), (193,32), (443,298), (383,331)], [(311,117), (229,42), (199,1), (239,25)], [(433,202), (283,161), (269,264), (337,295)], [(359,322), (257,140), (283,87), (383,357)], [(311,289), (331,286), (367,223), (229,24)], [(373,310), (419,6), (379,171), (251,63)]]
  | 53 => #[[(367,177), (263,30), (307,85), (233,116)], [(397,272), (307,196), (197,96), (359,45)], [(347,336), (281,95), (373,127), (229,62)], [(311,157), (421,229), (401,337), (389,265)], [(307,17), (211,53), (353,316), (197,196)], [(443,42), (349,293), (233,97), (263,5)], [(313,208), (271,74), (433,236), (211,68)], [(401,369), (293,77), (317,65), (349,307)]]
  | 55 => #[[(373,27), (353,41), (419,251), (233,223)], [(383,14), (421,74), (257,232), (211,2)], [(359,303), (229,122), (283,60), (227,1)], [(373,100), (229,206), (211,1), (263,29)], [(293,183), (419,134), (251,24), (197,10)], [(331,104), (193,142), (233,76), (421,165)], [(389,26), (353,258), (197,176), (277,239)], [(397,150), (227,199), (197,154), (199,45)]]
  | 57 => #[[(431,353), (283,158), (367,239), (211,4)], [(283,79), (271,259), (401,128), (277,262)], [(421,226), (229,31), (211,142), (311,291)], [(397,102), (401,64), (337,30), (373,6)], [(431,243), (281,87), (223,8), (307,245)], [(233,177), (211,71), (283,215), (193,78), (197,10)], [(421,157), (373,110), (263,105), (443,153)], [(401,32), (443,300), (277,204), (439,287)]]
  | 59 => #[[(431,29), (353,185), (197,14), (379,103)], [(443,80), (223,16), (317,260), (337,280)], [(439,167), (307,122), (349,191), (211,18)], [(397,135), (421,350), (389,125), (349,56)], [(431,92), (283,161), (277,140), (419,207)], [(439,303), (233,56), (227,209), (281,208)], [(383,229), (353,329), (197,2), (227,17)], [(359,326), (419,77), (193,74), (311,26)]]
  | 61 => #[[(331,194), (419,328), (307,99), (223,108)], [(277,192), (241,75), (283,137), (373,94)], [(443,202), (197,16), (223,36), (239,214)], [(389,108), (269,61), (211,23), (443,373)], [(337,50), (353,292), (439,56), (409,304)], [(431,135), (317,206), (373,280), (389,72)], [(281,106), (193,118), (353,259), (263,32)], [(311,154), (251,126), (433,423), (199,130)]]
  | 63 => #[[(271,102), (281,97), (197,53), (293,190)], [(277,138), (313,153), (199,128), (211,60)], [(449,68), (347,336), (283,99), (223,196)], [(389,374), (317,36), (367,21), (271,161)], [(277,166), (433,202), (239,150), (233,146)], [(277,46), (317,24), (197,173), (397,181)], [(397,382), (281,54), (317,247), (251,24)], [(401,32), (197,179), (251,21), (257,189)]]
  | 65 => #[[(349,76), (337,24), (241,29), (307,43)], [(397,89), (421,218), (251,60), (193,80)], [(401,191), (359,240), (281,143), (233,182)], [(373,310), (367,196), (397,243), (211,54)], [(307,70), (337,207), (241,54), (211,1)], [(257,140), (199,143), (347,90), (317,206)], [(443,176), (311,164), (409,321), (263,66)], [(383,147), (281,159), (389,26), (443,154)]]
  | 67 => #[[(359,254), (277,146), (269,244), (199,115)], [(379,206), (293,144), (251,58), (257,248)], [(431,225), (211,8), (223,116), (227,16)], [(353,277), (409,268), (317,130), (293,72)], [(431,135), (269,264), (311,115), (389,199)], [(397,164), (383,220), (409,315), (239,35)], [(449,46), (223,209), (421,91), (229,218)], [(401,369), (409,134), (197,96), (263,21)]]
  | 69 => #[[(353,344), (271,102), (241,66), (367,318)], [(349,36), (347,138), (311,56), (229,121)], [(307,93), (241,22), (337,229), (197,99)], [(331,185), (401,107), (227,180), (223,183)], [(389,44), (293,19), (227,144), (353,210)], [(409,137), (281,247), (367,53), (199,128)], [(337,50), (257,158), (379,163), (389,87)], [(353,43), (313,194), (251,63), (223,203)]]
  | _ => #[]
  (cases[g-1]?).getD []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block5 (g : Fin 8) : checkScaled 5 (g.val+1) (tests 5 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 5 (z.val+1) (tests 5 (z.val+1)) = true := by decide +kernel
  exact checked g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block7 (g : Fin 8) : checkScaled 7 (g.val+1) (tests 7 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 7 (z.val+1) (tests 7 (z.val+1)) = true := by decide +kernel
  exact checked g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block9 (g : Fin 8) : checkScaled 9 (g.val+1) (tests 9 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 9 (z.val+1) (tests 9 (z.val+1)) = true := by decide +kernel
  exact checked g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block11 (g : Fin 8) : checkScaled 11 (g.val+1) (tests 11 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 11 (z.val+1) (tests 11 (z.val+1)) = true := by decide +kernel
  exact checked g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block13 (g : Fin 8) : checkScaled 13 (g.val+1) (tests 13 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 13 (z.val+1) (tests 13 (z.val+1)) = true := by decide +kernel
  exact checked g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block15 (g : Fin 8) : checkScaled 15 (g.val+1) (tests 15 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 15 (z.val+1) (tests 15 (z.val+1)) = true := by decide +kernel
  exact checked g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block17 (g : Fin 8) : checkScaled 17 (g.val+1) (tests 17 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 17 (z.val+1) (tests 17 (z.val+1)) = true := by decide +kernel
  exact checked g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block19 (g : Fin 8) : checkScaled 19 (g.val+1) (tests 19 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 19 (z.val+1) (tests 19 (z.val+1)) = true := by decide +kernel
  exact checked g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block21 (g : Fin 8) : checkScaled 21 (g.val+1) (tests 21 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 21 (z.val+1) (tests 21 (z.val+1)) = true := by decide +kernel
  exact checked g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block23 (g : Fin 8) : checkScaled 23 (g.val+1) (tests 23 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 23 (z.val+1) (tests 23 (z.val+1)) = true := by decide +kernel
  exact checked g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block25 (g : Fin 8) : checkScaled 25 (g.val+1) (tests 25 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 25 (z.val+1) (tests 25 (z.val+1)) = true := by decide +kernel
  exact checked g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block27 (g : Fin 8) : checkScaled 27 (g.val+1) (tests 27 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 27 (z.val+1) (tests 27 (z.val+1)) = true := by decide +kernel
  exact checked g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block29 (g : Fin 8) : checkScaled 29 (g.val+1) (tests 29 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 29 (z.val+1) (tests 29 (z.val+1)) = true := by decide +kernel
  exact checked g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block31 (g : Fin 8) : checkScaled 31 (g.val+1) (tests 31 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 31 (z.val+1) (tests 31 (z.val+1)) = true := by decide +kernel
  exact checked g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block33 (g : Fin 8) : checkScaled 33 (g.val+1) (tests 33 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 33 (z.val+1) (tests 33 (z.val+1)) = true := by decide +kernel
  exact checked g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block35 (g : Fin 8) : checkScaled 35 (g.val+1) (tests 35 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 35 (z.val+1) (tests 35 (z.val+1)) = true := by decide +kernel
  exact checked g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block37 (g : Fin 8) : checkScaled 37 (g.val+1) (tests 37 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 37 (z.val+1) (tests 37 (z.val+1)) = true := by decide +kernel
  exact checked g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block39 (g : Fin 8) : checkScaled 39 (g.val+1) (tests 39 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 39 (z.val+1) (tests 39 (z.val+1)) = true := by decide +kernel
  exact checked g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block41 (g : Fin 8) : checkScaled 41 (g.val+1) (tests 41 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 41 (z.val+1) (tests 41 (z.val+1)) = true := by decide +kernel
  exact checked g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block43 (g : Fin 8) : checkScaled 43 (g.val+1) (tests 43 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 43 (z.val+1) (tests 43 (z.val+1)) = true := by decide +kernel
  exact checked g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block45 (g : Fin 8) : checkScaled 45 (g.val+1) (tests 45 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 45 (z.val+1) (tests 45 (z.val+1)) = true := by decide +kernel
  exact checked g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block47 (g : Fin 8) : checkScaled 47 (g.val+1) (tests 47 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 47 (z.val+1) (tests 47 (z.val+1)) = true := by decide +kernel
  exact checked g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block49 (g : Fin 8) : checkScaled 49 (g.val+1) (tests 49 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 49 (z.val+1) (tests 49 (z.val+1)) = true := by decide +kernel
  exact checked g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block51 (g : Fin 8) : checkScaled 51 (g.val+1) (tests 51 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 51 (z.val+1) (tests 51 (z.val+1)) = true := by decide +kernel
  exact checked g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block53 (g : Fin 8) : checkScaled 53 (g.val+1) (tests 53 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 53 (z.val+1) (tests 53 (z.val+1)) = true := by decide +kernel
  exact checked g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block55 (g : Fin 8) : checkScaled 55 (g.val+1) (tests 55 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 55 (z.val+1) (tests 55 (z.val+1)) = true := by decide +kernel
  exact checked g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block57 (g : Fin 8) : checkScaled 57 (g.val+1) (tests 57 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 57 (z.val+1) (tests 57 (z.val+1)) = true := by decide +kernel
  exact checked g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block59 (g : Fin 8) : checkScaled 59 (g.val+1) (tests 59 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 59 (z.val+1) (tests 59 (z.val+1)) = true := by decide +kernel
  exact checked g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block61 (g : Fin 8) : checkScaled 61 (g.val+1) (tests 61 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 61 (z.val+1) (tests 61 (z.val+1)) = true := by decide +kernel
  exact checked g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block63 (g : Fin 8) : checkScaled 63 (g.val+1) (tests 63 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 63 (z.val+1) (tests 63 (z.val+1)) = true := by decide +kernel
  exact checked g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block65 (g : Fin 8) : checkScaled 65 (g.val+1) (tests 65 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 65 (z.val+1) (tests 65 (z.val+1)) = true := by decide +kernel
  exact checked g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block67 (g : Fin 8) : checkScaled 67 (g.val+1) (tests 67 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 67 (z.val+1) (tests 67 (z.val+1)) = true := by decide +kernel
  exact checked g

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem block69 (g : Fin 8) : checkScaled 69 (g.val+1) (tests 69 (g.val+1)) = true := by
  have checked : ∀ z : Fin 8, checkScaled 69 (z.val+1) (tests 69 (z.val+1)) = true := by decide +kernel
  exact checked g

theorem all_small_checks {m g : Nat} (lo : 5≤m) (hi : m≤69) (odd : m%2=1)
    (hg : 0<g) (gmax : g≤8) : checkScaled m g (tests m g) = true := by
  have pick : m=5 ∨ m=7 ∨ m=9 ∨ m=11 ∨ m=13 ∨ m=15 ∨ m=17 ∨ m=19 ∨ m=21 ∨ m=23 ∨ m=25 ∨ m=27 ∨ m=29 ∨ m=31 ∨ m=33 ∨ m=35 ∨ m=37 ∨ m=39 ∨ m=41 ∨ m=43 ∨ m=45 ∨ m=47 ∨ m=49 ∨ m=51 ∨ m=53 ∨ m=55 ∨ m=57 ∨ m=59 ∨ m=61 ∨ m=63 ∨ m=65 ∨ m=67 ∨ m=69 := by omega
  let idx : Fin 8 := ⟨g-1,by omega⟩
  have eq : idx.val+1=g := by dsimp [idx]; omega
  rcases pick with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simpa only [eq] using block5 idx
  · simpa only [eq] using block7 idx
  · simpa only [eq] using block9 idx
  · simpa only [eq] using block11 idx
  · simpa only [eq] using block13 idx
  · simpa only [eq] using block15 idx
  · simpa only [eq] using block17 idx
  · simpa only [eq] using block19 idx
  · simpa only [eq] using block21 idx
  · simpa only [eq] using block23 idx
  · simpa only [eq] using block25 idx
  · simpa only [eq] using block27 idx
  · simpa only [eq] using block29 idx
  · simpa only [eq] using block31 idx
  · simpa only [eq] using block33 idx
  · simpa only [eq] using block35 idx
  · simpa only [eq] using block37 idx
  · simpa only [eq] using block39 idx
  · simpa only [eq] using block41 idx
  · simpa only [eq] using block43 idx
  · simpa only [eq] using block45 idx
  · simpa only [eq] using block47 idx
  · simpa only [eq] using block49 idx
  · simpa only [eq] using block51 idx
  · simpa only [eq] using block53 idx
  · simpa only [eq] using block55 idx
  · simpa only [eq] using block57 idx
  · simpa only [eq] using block59 idx
  · simpa only [eq] using block61 idx
  · simpa only [eq] using block63 idx
  · simpa only [eq] using block65 idx
  · simpa only [eq] using block67 idx
  · simpa only [eq] using block69 idx

#print axioms all_small_checks
end StrongRudin.Quartet.Pilot01211.ScaledSieve
