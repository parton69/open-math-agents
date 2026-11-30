import OddValuation17.Certificate173

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1392 : Certificate := (P (P (P (P (P (S (State.search 70499 90720 53 3) chunk1391) D) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 145 D) D)) D) (E (J 151 D) D)) D) D) D) D) D) D) (E (J 177 D) D)) D) (E (J 187 D) D)) (E (J 193 D) D)) D) (E (J 209 D) D)) (E (J 217 D) D)) D) (E (J 237 D) D)) D) D) D) (E (J 305 D) D)) D) D) (E (J 403 D) D)) D) (E (J 535 D) D)) D) D) (E (J 1185 D) D)) (E (J 2159 D) D)) D)) D)) D) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 203 D) D)) D) (E (J 213 D) D)) D) D) D) D) D) D) (E (J 269 D) D)) D) (E (J 295 D) D)) (E (J 311 D) D)) D) (E (J 351 D) D)) (E (J 375 D) D)) D) (E (J 443 D) D)) D) D) D) (E (J 745 D) D)) D) D) (E (J 1861 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1392 : (State.search 70499 90720 43 3).Closed :=
  checkCertificate_sound cert_chunk1392 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1393 : Certificate := (P (P (P (P (P (P (P (S (State.search 2431 3024 43 4) chunk1383) (E (S (State.search 99671 127008 43 3) chunk1384) D)) D) (E (S (State.search 89947 114912 39 3) chunk1386) D)) D) D) (E (P (P (P (P (S (State.search 75361 96768 41 3) chunk1389) D) (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 261 D) D)) (E (J 269 D) D)) D) D) (E (J 295 D) D)) D) (E (J 317 D) D)) D) D) D) D) D) D) (E (J 459 D) D)) D) (E (J 539 D) D)) (E (J 593 D) D)) D) (E (J 753 D) D)) (E (J 881 D) D)) D) (E (J 1367 D) D)) D) D) D)) (E (J 95 D) D))) D) D) (E (P (P (P (P D D) (E (J 99 D) D)) D) D) D))) (E (P (P (P (P (P (P (S (State.search 70499 90720 43 3) chunk1392) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 241 D) D)) D) D) (E (J 263 D) D)) D) (E (J 281 D) D)) D) D) D) D) D) D) (E (J 385 D) D)) D) (E (J 439 D) D)) (E (J 475 D) D)) D) (E (J 573 D) D)) (E (J 643 D) D)) D) (E (J 871 D) D)) D) D) D) (E (J 4311 D) D))) D)) D) (E (J 111 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 599 D) D)) (E (J 639 D) D)) D) D) (E (J 813 D) D)) D) (E (J 1009 D) D)) D) D) D) D) D) D) (E (J 41861 D) D))) (E (J 121 D) D))) D) D) (E (J 265 D) (E (J 363 D) D))) (E (P (P (P (P (P (P D (E (J 97 D) D)) D) (E (J 129 D) D)) D) D) (E (J 383 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1393 : (State.search 2431 3024 29 4).Closed :=
  checkCertificate_sound cert_chunk1393 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1394 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 123 D) D)) (E (J 127 D) D)) D) D)) (E (P (P (P (P D (E (J 127 D) D)) (E (J 129 D) D)) D) (E (J 135 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) (E (J 133 D) D)) (E (J 137 D) D)) D) (E (J 143 D) D)) (E (J 147 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 145 D) D)) D) (E (J 153 D) D)) (E (J 157 D) D)) D) (E (J 165 D) D)) (E (J 171 D) D)) D) (E (J 185 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 165 D) D)) D) (E (J 173 D) D)) (E (J 179 D) D)) D) (E (J 191 D) D)) (E (J 199 D) D)) D) (E (J 217 D) D)) D) D) D) (E (J 271 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1394 : (State.search 55913 72576 83 3).Closed :=
  checkCertificate_sound cert_chunk1394 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1395 : Certificate := (P (P (P (P (P (P (S (State.search 55913 72576 83 3) chunk1394) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 183 D) D)) D) (E (J 195 D) D)) (E (J 201 D) D)) D) (E (J 217 D) D)) (E (J 227 D) D)) D) (E (J 249 D) D)) D) D) D) (E (J 323 D) D)) D) D) (E (J 437 D) D)) D) D)) D) D) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 225 D) D)) D) (E (J 243 D) D)) (E (J 253 D) D)) D) (E (J 279 D) D)) (E (J 295 D) D)) D) (E (J 335 D) D)) D) D) D) (E (J 483 D) D)) D) D) (E (J 791 D) D)) D) (E (J 1515 D) D)) D)) D)) (E (J 77 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 247 D) D)) D) (E (J 267 D) D)) (E (J 281 D) D)) D) (E (J 313 D) D)) (E (J 333 D) D)) D) (E (J 383 D) D)) D) D) D) (E (J 593 D) D)) D) D) (E (J 1133 D) D)) D) (E (J 3575 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1395 : (State.search 55913 72576 71 3).Closed :=
  checkCertificate_sound cert_chunk1395 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1396 : Certificate := (P (P (P (P (P (P (S (State.search 55913 72576 71 3) chunk1395) D) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 311 D) D)) D) (E (J 345 D) D)) (E (J 367 D) D)) D) (E (J 421 D) D)) (E (J 459 D) D)) D) (E (J 563 D) D)) D) D) D) (E (J 1167 D) D)) D) D) (E (J 18717 D) D))) D)) D) D) (E (J 93 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 365 D) D)) D) D) D) D) D) D) (E (J 563 D) D)) D) (E (J 689 D) D)) (E (J 779 D) D)) D) (E (J 1083 D) D)) (E (J 1365 D) D)) D) (E (J 3051 D) D)) D)) D)) (E (J 99 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 411 D) D)) D) (E (J 455 D) D)) D) D) D) D) D) D) (E (J 815 D) D)) D) (E (J 1105 D) D)) (E (J 1359 D) D)) D) (E (J 2661 D) D)) (E (J 5397 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1396 : (State.search 55913 72576 59 3).Closed :=
  checkCertificate_sound cert_chunk1396 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1397 : Certificate := (P (P (P (P (P (S (State.search 2431 3024 29 4) chunk1393) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (S (State.search 55913 72576 59 3) chunk1396) D) D) (E (J 121 (P (P (P (P (P (P (P D D) D) (E (J 1825 D) D)) D) (E (J 3231 D) D)) D) D)) D)) D) D) (E (J 171 D) D)) D) (E (J 257 D) D)) (E (J 363 D) D)) D) (E (J 5665 D) D))) (E (J 39 (P (P (P (P D (E (J 249 D) D)) D) (E (J 487 D) D)) (E (J 1065 D) D))) D))) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 5955 D) D)) D) D)) (E (J 113 D) D)) D) (E (J 117 D) D)) (E (J 119 D) D)) D) (E (J 125 D) D)) D) D) D) (E (J 143 D) D)) D) D) (E (J 161 D) D)) D) (E (J 179 D) D)) D) D) (E (J 221 D) D)) (E (J 241 D) D)) D) (E (J 301 D) D)) D) D) (E (J 539 D) D)) (E (J 765 D) D)) D) D)) (E (J 63 D) (E (J 63 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1397 : (State.search 2431 3024 19 4).Closed :=
  checkCertificate_sound cert_chunk1397 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1398 : Certificate := (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (P (P D (E (P D (E (J 63 D) D)) D)) D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (P (P D (E (P D (E (J 73 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D (E (J 97 D) D)) D) (E (J 119 D) D)) D)) D) (E (P (P (P (P (P D (E (J 129 D) D)) D) (E (J 173 D) D)) (E (J 213 D) D)) D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (P D (E (P D D) D)) D)) D) (E (P (P (P D (E (P (P D (E (J 127 D) D)) D) D)) (E (P (P (P D (E (J 149 D) D)) D) (E (J 209 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 365 D) D)) D) D)) (E (J 43 (P (P (P D D) (E (J 615 D) D)) D)) D)) D) (E (J 49 (P D D)) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (J 45 (P (P (P D D) D) (E (J 1727 D) D))) D)) (E (J 47 (P (P D D) D)) D)) D) (E (J 55 D) D)) D) D) (E (J 77 D) D)) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1398 : (State.search 1859 2196 23 5).Closed :=
  checkCertificate_sound cert_chunk1398 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1399 : Certificate := (P (P (P (S (State.search 1859 2196 23 5) chunk1398) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P D (E (J 605 D) D)) D) D)) D)) D) (E (P (P (P (P D D) (E (J 49 D) D)) (E (J 51 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 57 D) D)) D) (E (J 65 D) D)) (E (J 71 D) D)) D) (E (J 87 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 65 D) D)) D) (E (J 77 D) D)) (E (J 83 D) D)) D) (E (J 107 D) D)) D) D) (E (J 241 D) D)) D)) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) D) (E (J 161 D) D)) D) (E (J 235 D) D)) (E (J 317 D) D)) D) (E (J 1777 D) D))) D)) D) (E (P D D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 57 D) D)) D)) D) (E (P (P (P (P (P D (E (J 61 D) D)) D) (E (J 69 D) D)) (E (J 75 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 107 D) D)) (E (J 123 D) D)) D) (E (J 181 D) D)) D) D) D)) (E (J 31 (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 109 D) D)) D) (E (J 141 D) D)) (E (J 167 D) D)) D) (E (J 297 D) D)) D) D)) D)) D) D) (E (J 45 (P (P (P (P D (E (J 373 D) D)) D) D) (E (J 3205 D) D))) D)) D) (E (J 77 D) (E (J 99 D) D))) (E (P (P (P D (E (J 53 D) D)) D) (E (J 105 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1399 : (State.search 1859 2196 17 5).Closed :=
  checkCertificate_sound cert_chunk1399 _ (by decide +kernel)

end OddValuation17
