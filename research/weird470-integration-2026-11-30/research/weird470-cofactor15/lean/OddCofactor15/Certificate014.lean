import OddCofactor15.Certificate013
namespace OddCofactor15
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk112 : Certificate := (P (P (P (P (P (P (P (S (State.search 475 620 97 3) chunk111) D) D) D) (E (J 97 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 285 D) D)) (E (J 293 D) D)) D) D) D) D) (E (J 341 D) D)) (E (J 353 D) D)) D) D) (E (J 399 D) D)) D) (E (J 441 D) D)) D) D) D) D) D) D) (E (J 773 D) D)) D) (E (J 1029 D) D)) (E (J 1247 D) D)) D) (E (J 2261 D) D)) (E (J 3969 D) D)) D)) D)) D) D) (E (J 107 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 339 D) D)) D) D) (E (J 369 D) D)) (E (J 383 D) D)) D) D) D) D) (E (J 469 D) D)) (E (J 493 D) D)) D) D) (E (J 589 D) D)) D) (E (J 685 D) D)) D) D) D) D) D) D) (E (J 2037 D) D)) D) (E (J 5923 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk112 : (State.search 475 620 83 3).Closed :=
  checkCertificate_sound cert_chunk112 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk113 : Certificate := (P (P (P (P (P (P (S (State.search 475 620 83 3) chunk112) D) (E (J 113 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 425 D) D)) D) D) (E (J 477 D) D)) (E (J 497 D) D)) D) D) D) D) (E (J 653 D) D)) (E (J 701 D) D)) D) D) (E (J 913 D) D)) D) (E (J 1169 D) D)) D) D) D) D) D) D)) D)) D) D) (E (J 129 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 643 D) D)) D) D) (E (J 755 D) D)) D) D) (E (J 933 D) D)) (E (J 1017 D) D)) D) D) D) D) (E (J 1987 D) D)) (E (J 2505 D) D)) D) D) (E (J 14877 D) D))) D)) (E (J 135 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 757 D) D)) D) (E (J 851 D) D)) D) D) (E (J 1061 D) D)) D) D) (E (J 1447 D) D)) (E (J 1659 D) D)) D) D) D) D) (E (J 8147 D) D)) (E (J 54151 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk113 : (State.search 475 620 71 3).Closed :=
  checkCertificate_sound cert_chunk113 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk114 : Certificate := (P (P (P (S (State.search 25 31 23 4) chunk109) D) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 475 620 71 3) chunk113) D) (E (J 153 (P (P (P (P (P (P (P (P D D) (E (J 2031 D) D)) D) (E (J 2889 D) D)) D) D) (E (J 8837 D) D)) D)) D)) D) D) (E (J 197 D) D)) (E (J 223 D) D)) D) D) (E (J 385 D) D)) D) D) (E (J 4461 D) D))) (E (J 53 (P (P (P (P D (E (J 417 D) D)) (E (J 541 D) D)) D) D)) (E (J 53 D) D)))) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 1029 D) D)) D)) D) D) (E (P (P (P (P (P D D) (E (J 1563 D) D)) (E (J 1869 D) D)) D) D) D)) D) (E (J 131 (P (P (P (P (P (P D D) D) (E (J 2495 D) D)) (E (J 3373 D) D)) D) D)) D)) D) D) D) D) D) D) (E (J 149 D) D)) D) (E (J 157 D) D)) (E (J 163 D) D)) D) (E (J 173 D) D)) (E (J 179 D) D)) D) (E (J 193 D) D)) D) D) D) (E (J 235 D) D)) D) D) (E (J 289 D) D)) D) (E (J 351 D) D)) D) D) (E (J 551 D) D)) (E (J 699 D) D)) D) (E (J 1673 D) D)) D)) (E (J 81 D) (E (J 83 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk114 : (State.search 25 31 17 4).Closed :=
  checkCertificate_sound cert_chunk114 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk115 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (J 77 (P D (E D D))) D)) (E (J 81 D) D)) D) (E (J 87 D) D)) D) D) (E (J 99 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) (E (J 103 D) D)) D) D) (E (J 121 D) D)) (E (J 131 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 99 D) D)) D) (E (J 105 D) D)) D) D) (E (J 117 D) D)) (E (J 123 D) D)) D) (E (J 137 D) D)) D) D) (E (J 171 D) D)) (E (J 189 D) D)) D) D) (E (J 293 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk115 : (State.search 5375 6864 47 3).Closed :=
  checkCertificate_sound cert_chunk115 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk116 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 75 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) (E (J 91 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) (E (J 95 D) D)) D) D) (E (J 111 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 103 D) D)) (E (J 107 D) D)) D) (E (J 117 D) D)) D) D) (E (J 141 D) D)) (E (J 153 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 111 D) D)) D) (E (J 119 D) D)) D) D) (E (J 135 D) D)) (E (J 143 D) D)) D) (E (J 161 D) D)) D) D) (E (J 211 D) D)) (E (J 239 D) D)) D) D) (E (J 435 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk116 : (State.search 5125 6552 47 3).Closed :=
  checkCertificate_sound cert_chunk116 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk117 : Certificate := (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 69 D) D)) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (J 71 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 83 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 77 D) D)) (E (J 81 D) D)) D) (E (J 85 D) D)) D) D) (E (J 99 D) D)) (E (J 103 D) D)) D) D) D)) D) D) D)) D) (E (P (S (State.search 5375 6864 47 3) chunk115) D) D)) (E (P (P (S (State.search 5125 6552 47 3) chunk116) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 127 D) D)) D) D) (E (J 141 D) D)) D) (E (J 153 D) D)) D) D) (E (J 183 D) D)) (E (J 197 D) D)) D) (E (J 235 D) D)) D) D) (E (J 357 D) D)) (E (J 445 D) D)) D) D) (E (J 2773 D) D))) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk117 : (State.search 125 156 41 4).Closed :=
  checkCertificate_sound cert_chunk117 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk118 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 83 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 103 D) D)) (E (J 107 D) D)) D) (E (J 119 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 99 D) D)) D) D) (E (J 109 D) D)) (E (J 115 D) D)) D) (E (J 127 D) D)) D) D) (E (J 155 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 113 D) D)) D) (E (J 121 D) D)) D) D) (E (J 139 D) D)) (E (J 147 D) D)) D) (E (J 167 D) D)) D) D) (E (J 221 D) D)) (E (J 251 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk118 : (State.search 4625 5928 53 3).Closed :=
  checkCertificate_sound cert_chunk118 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk119 : Certificate := (P (P (P (P (P (P (S (State.search 4625 5928 53 3) chunk118) D) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 137 D) D)) D) D) (E (J 155 D) D)) D) (E (J 171 D) D)) D) D) (E (J 207 D) D)) (E (J 225 D) D)) D) (E (J 277 D) D)) D) D) (E (J 463 D) D)) (E (J 621 D) D)) D) D)) D)) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 187 D) D)) D) D) (E (J 221 D) D)) D) (E (J 255 D) D)) D) D) (E (J 347 D) D)) (E (J 401 D) D)) D) (E (J 599 D) D)) D) D) (E (J 4513 D) D))) D)) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 237 D) D)) D) D) (E (J 293 D) D)) D) (E (J 357 D) D)) D) D) (E (J 565 D) D)) (E (J 721 D) D)) D) (E (J 1789 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk119 : (State.search 4625 5928 41 3).Closed :=
  checkCertificate_sound cert_chunk119 _ (by decide +kernel)

end OddCofactor15
