import OddValuation17.Certificate061

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk496 : Certificate := (P (P (P (P (P (P (P (S (State.search 96875 124992 67 3) chunk495) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 137 D) D)) D) (E (J 143 D) D)) (E (J 147 D) D)) D) (E (J 157 D) D)) D) D) D) (E (J 183 D) D)) D) D) (E (J 217 D) D)) D) (E (J 249 D) D)) D) D) (E (J 335 D) D)) (E (J 383 D) D)) D) (E (J 561 D) D)) D) D) D)) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 145 D) D)) (E (J 147 D) D)) D) (E (J 157 D) D)) (E (J 161 D) D)) D) (E (J 173 D) D)) D) D) D) (E (J 205 D) D)) D) D) (E (J 245 D) D)) D) (E (J 287 D) D)) D) D) (E (J 409 D) D)) (E (J 485 D) D)) D) (E (J 811 D) D)) D) D)) D)) D) D) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 187 D) D)) D) (E (J 199 D) D)) (E (J 205 D) D)) D) (E (J 221 D) D)) (E (J 231 D) D)) D) (E (J 255 D) D)) D) D) D) (E (J 335 D) D)) D) D) (E (J 457 D) D)) D) (E (J 631 D) D)) D) D) (E (J 1797 D) D)) (E (J 5699 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk496 : (State.search 96875 124992 53 3).Closed :=
  checkCertificate_sound cert_chunk496 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk497 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 107 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) D) D) D) (E (J 131 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 121 D) D)) D) (E (J 127 D) D)) D) D) D) (E (J 143 D) D)) D) D) (E (J 163 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 135 D) D)) (E (J 137 D) D)) D) (E (J 145 D) D)) D) D) D) (E (J 169 D) D)) D) D) (E (J 195 D) D)) D) (E (J 221 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 141 D) D)) (E (J 145 D) D)) D) (E (J 155 D) D)) D) D) D) (E (J 179 D) D)) D) D) (E (J 211 D) D)) D) (E (J 241 D) D)) D) D) (E (J 321 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk497 : (State.search 90625 117180 71 3).Closed :=
  checkCertificate_sound cert_chunk497 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk498 : Certificate := (P (P (P (P (P (P (S (State.search 90625 117180 71 3) chunk497) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 151 D) D)) D) (E (J 161 D) D)) (E (J 165 D) D)) D) (E (J 177 D) D)) D) D) D) (E (J 211 D) D)) D) D) (E (J 255 D) D)) D) (E (J 301 D) D)) D) D) (E (J 439 D) D)) (E (J 525 D) D)) D) D)) D) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 187 D) D)) (E (J 195 D) D)) D) (E (J 209 D) D)) (E (J 217 D) D)) D) (E (J 239 D) D)) D) D) D) (E (J 305 D) D)) D) D) (E (J 405 D) D)) D) (E (J 537 D) D)) D) D) (E (J 1197 D) D)) (E (J 2201 D) D)) D)) D)) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 209 D) D)) (E (J 217 D) D)) D) (E (J 235 D) D)) (E (J 247 D) D)) D) (E (J 275 D) D)) D) D) D) (E (J 367 D) D)) D) D) (E (J 521 D) D)) D) (E (J 759 D) D)) D) D) (E (J 3469 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk498 : (State.search 90625 117180 59 3).Closed :=
  checkCertificate_sound cert_chunk498 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk499 : Certificate := (P (P (P (P (S (State.search 3125 3906 37 4) chunk494) D) D) (E (P (P (P (P (P (P (P (P (P (P (S (State.search 96875 124992 53 3) chunk496) D) D) (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 333 D) D)) D) (E (J 375 D) D)) (E (J 399 D) D)) D) (E (J 467 D) D)) (E (J 513 D) D)) D) (E (J 647 D) D)) D) D) D) (E (J 1595 D) D)) D) D)) D)) D) (E (J 99 (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 949 D) D)) D) (E (J 1365 D) D)) (E (J 1779 D) D)) D) (E (J 4941 D) D)) (E (J 83209 D) D))) D)) (E (J 113 (P (P (P (P (P D D) D) D) D) D)) D)) D) (E (J 161 D) D)) D) D) (E (P (P (P D (E (J 191 D) D)) D) D) D))) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 90625 117180 59 3) chunk498) D) D) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 313 D) D)) D) (E (J 347 D) D)) (E (J 369 D) D)) D) (E (J 425 D) D)) (E (J 463 D) D)) D) (E (J 571 D) D)) D) D) D) (E (J 1197 D) D)) D) D) (E (J 30623 D) D))) D)) D) D) (E (J 103 (P (P (P (P (P (P (P (P D D) D) D) (E (J 1195 D) D)) D) (E (J 1941 D) D)) (E (J 2897 D) D)) D)) D)) D) (E (J 129 D) D)) (E (J 149 D) D)) D) (E (J 247 D) D)) D) D)) (E (J 33 (P (P D (E (J 345 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk499 : (State.search 3125 3906 29 4).Closed :=
  checkCertificate_sound cert_chunk499 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk500 : Certificate := (P (P (P (P (P (S (State.search 3125 3906 29 4) chunk499) D) D) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 517 D) D)) D) D)) D) D) D) (E (J 91 (P (P (P (P (P (P (P D D) (E (J 827 D) D)) (E (J 983 D) D)) D) (E (J 1631 D) D)) D) D)) D)) D) D) (E (J 97 (P (P (P (P (P D (E (J 1307 D) D)) D) (E (J 2469 D) D)) (E (J 4663 D) D)) D)) D)) D) (E (J 105 (P (P D (E (J 3015 D) D)) (E (J 6183 D) D))) D)) D) D) (E (J 117 D) D)) (E (J 123 D) D)) D) (E (J 137 D) D)) D) D) (E (J 171 D) D)) (E (J 189 D) D)) D) D) (E (J 297 D) D)) D) D) (E (J 1009 D) D)) D)) (E (J 47 D) D))) D) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 273 D) D)) (E (J 287 D) D)) D) (E (J 327 D) D)) D) D) D) (E (J 467 D) D)) D) D) (E (J 749 D) D)) D) (E (J 1367 D) D)) D) D)) (E (J 93 D) (E (J 93 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk500 : (State.search 3125 3906 19 4).Closed :=
  checkCertificate_sound cert_chunk500 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk501 : Certificate := (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (P (P D D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 235 D) D)) (E (J 269 D) D)) D) D) (E (J 551 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 201 D) D)) D) D) D)) D) D) (E (J 51 (P (P (P (P (P D (E (J 317 D) D)) (E (J 385 D) D)) D) D) (E (J 1411 D) D))) D)) D) (E (J 55 (P (P (P (P D D) (E (J 831 D) D)) (E (J 1521 D) D)) D)) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 341 D) D)) (E (J 419 D) D)) D) D) D)) D) D) (E (J 57 (P (P (P D D) (E (J 1757 D) D)) (E (J 44337 D) D))) D)) D) (E (J 65 D) D)) (E (J 71 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk501 : (State.search 15625 19531 37 4).Closed :=
  checkCertificate_sound cert_chunk501 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk502 : Certificate := (J 13 (P (P (P (P (P (P (P (P (P (P (P (S (State.search 15625 19531 37 4) chunk501) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 61 (P D D)) D)) D) D) (E (J 69 D) D)) D) D) (E (J 83 D) D)) D) (E (J 101 D) D)) (E (J 113 D) D)) D) (E (J 161 D) D)) D) D) D)) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 67 D) D)) (E (J 71 D) D)) D) D) (E (J 83 D) D)) D) D) (E (J 103 D) D)) D) (E (J 129 D) D)) (E (J 151 D) D)) D) (E (J 249 D) D)) D) D)) D)) D) D) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 173 D) D)) (E (J 191 D) D)) D) D) (E (J 301 D) D)) D) D) (E (J 1065 D) D)) D)) (E (J 49 D) D))) D) (E (J 73 D) (E (J 93 D) D))) (E (J 133 D) (E (J 241 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk502 : (State.search 15625 19531 7 4).Closed :=
  checkCertificate_sound cert_chunk502 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk503 : Certificate := (E (J 13 (P (P (P (P (S (State.search 625 781 23 4) chunk486) D) (E (J 73 (P (P (P (P (S (State.search 11875 15620 83 3) chunk487) D) (E (J 1013 D) D)) D) D)) (E (J 89 D) (E (J 91 D) D)))) (E (J 129 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 739 D) D)) D) D) (E (J 909 D) D)) (E (J 987 D) D)) D) D) D) D) (E (J 1879 D) D)) (E (J 2339 D) D)) D) D) (E (J 10463 D) D))) (E (J 223 D) (E (J 235 D) D)))) D)) (E (J 13 (P (P (S (State.search 3125 3906 19 4) chunk500) (E (J 133 D) (E (J 237 D) (E (J 249 D) D)))) D)) (E (S (State.search 15625 19531 7 4) chunk502) (E (J 13 (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 161 D) D)) D) D) D)) (E (J 31 (P (P (P (P D D) (E (J 251 D) D)) D) D)) D)) D) D) (E (J 43 D) D)) D) (E (J 73 D) D)) (E (J 133 D) (E (J 241 D) D))) D)) (E (J 13 (P (P (P (P (P (P D D) (E (J 43 D) D)) D) (E (J 73 D) D)) (E (J 133 D) D)) D)) (E (J 13 (P (P D (E (J 133 D) D)) D)) (E (J 13 D) (E (J 13 D) D))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk503 : (State.power 1 1 5 4 4).Closed :=
  checkCertificate_sound cert_chunk503 _ (by decide +kernel)

end OddValuation17
