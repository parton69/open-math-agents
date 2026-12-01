import OddValuation17.Certificate182

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1464 : Certificate := (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (P D D) D)) D) D) D)) (E (P (P (P (P D (E (P (P D (E (J 139 D) D)) D) D)) D) D) (E (P (P (P (P (P (P D D) (E (J 163 D) D)) D) (E (J 181 D) D)) D) D) D)) D)) D) (E (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 157 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) D) (E (J 189 D) D)) D) (E (J 213 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (J 203 D) D)) D) (E (J 231 D) D)) D) D) (E (J 303 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 205 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (J 215 D) D)) D) D) (E (J 259 D) D)) D) (E (J 307 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 233 D) D)) D) D) (E (J 287 D) D)) D) (E (J 347 D) D)) D) D) (E (J 541 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 289 D) D)) D) D) (E (J 377 D) D)) D) (E (J 489 D) D)) D) D) (E (J 983 D) D)) (E (J 1569 D) D)) D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1464 : (State.search 2261 2880 61 4).Closed :=
  checkCertificate_sound cert_chunk1464 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1465 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P D D) D) (E (J 231 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 243 D) D)) D) D) (E (J 301 D) D)) D) (E (J 369 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 267 D) D)) D) D) (E (J 341 D) D)) D) (E (J 429 D) D)) D) D) (E (J 769 D) D)) D)) D) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 343 D) D)) D) D) (E (J 475 D) D)) D) (E (J 667 D) D)) D) D) (E (J 2123 D) D)) (E (J 11045 D) D))) D)) D) D) (E (J 77 (P (P (P (P (P (P (P (P (P (P D (E (J 421 D) D)) D) D) D) (E (J 685 D) D)) D) D) (E (J 1525 D) D)) D) (E (J 19027 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1465 : (State.search 133399 172800 61 3).Closed :=
  checkCertificate_sound cert_chunk1465 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1466 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (J 259 D) D)) D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 307 D) D)) D) D) (E (J 407 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 449 D) D)) D) D) (E (J 701 D) D)) D) (E (J 1215 D) D)) D) D) D)) (E (J 75 (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 541 D) D)) D) D) (E (J 957 D) D)) D) (E (J 2263 D) D)) D)) D)) D) (E (J 81 (P (P (P (P (P (P (P (P D (E (J 517 D) D)) D) D) D) (E (J 981 D) D)) D) D) (E (J 4639 D) D))) D)) D) D) (E (J 91 (P (P (P (P D D) (E (J 2041 D) D)) D) D)) D)) (E (J 97 (P (P D (E (J 2877 D) D)) D)) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1466 : (State.search 119833 155520 55 3).Closed :=
  checkCertificate_sound cert_chunk1466 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1467 : Certificate := (P (P (P (P (P (P (P (P (P (S (State.search 2261 2880 61 4) chunk1464) (E (S (State.search 133399 172800 61 3) chunk1465) D)) D) D) (E (S (State.search 119833 155520 55 3) chunk1466) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D D) D) (E (J 667 D) D)) D) D) D)) D) (E (J 81 (P (P (P (P (P (P (P D D) D) D) (E (J 1119 D) D)) D) D) (E (J 11037 D) D))) D)) D) D) (E (J 89 (P (P (P (P D (E (J 1275 D) D)) D) D) D)) D)) (E (J 93 (P (P (P D D) (E (J 2481 D) D)) D)) D)) D) (E (J 101 D) D)) D) D) (E (J 117 D) D)) (E (J 127 D) D)) D) D) (E (J 167 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) D) D) D)) D) D) (E (J 91 (P (P (P D (E (J 2097 D) D)) D) D)) D)) D) (E (J 97 D) D)) D) D) (E (J 109 D) D)) (E (J 113 D) D)) D) (E (J 125 D) D)) D) D) (E (J 153 D) D)) (E (J 167 D) D)) D) D) (E (J 247 D) D)) D) D) (E (J 603 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1467 : (State.search 2261 2880 43 4).Closed :=
  checkCertificate_sound cert_chunk1467 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1468 : Certificate := (P (P (P (P (P (P (S (State.search 2261 2880 43 4) chunk1467) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) D) D) (E (J 103 D) D)) D) (E (J 109 D) D)) D) D) (E (J 123 D) D)) (E (J 129 D) D)) D) (E (J 145 D) D)) D) D) (E (J 185 D) D)) (E (J 207 D) D)) D) D) (E (J 343 D) D)) D) D) (E (J 1823 D) D))) D)) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 125 D) D)) D) D) (E (J 141 D) D)) D) (E (J 153 D) D)) D) D) (E (J 183 D) D)) (E (J 197 D) D)) D) (E (J 235 D) D)) D) D) (E (J 359 D) D)) (E (J 449 D) D)) D) D) (E (J 2951 D) D))) D)) D) D) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 269 D) D)) D) D) D) (E (J 359 D) D)) D) D) (E (J 505 D) D)) D) (E (J 727 D) D)) D) D) (E (J 2901 D) D))) (E (J 75 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1468 : (State.search 2261 2880 31 4).Closed :=
  checkCertificate_sound cert_chunk1468 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1469 : Certificate := (P (P (P (P (P (S (State.search 119 144 29 5) chunk1453) D) D) (E (P (P (P (S (State.search 2737 3456 31 4) chunk1463) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) (E (J 125 D) D)) D) D) (E (J 143 D) D)) (E (J 151 D) D)) D) (E (J 173 D) D)) D) D) (E (J 233 D) D)) (E (J 267 D) D)) D) D) (E (J 543 D) D)) D) D)) (E (J 51 D) D))) D) D) (E (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (J 47 D) D)) (E (J 51 D) D)) D) D) D))) D) (E (J 21 (P (P (P (P (S (State.search 2261 2880 31 4) chunk1468) (E (J 83 (P (P (P (P (P (P (P (P (P D (E (J 513 D) D)) D) (E (J 647 D) D)) D) D) D) (E (J 1601 D) D)) D) D)) (E (J 93 D) D))) D) D) (E (J 317 D) (E (J 751 D) D)))) (E (J 21 (P (P (P (P (P (P (P (P (P (P D (E (J 51 D) D)) D) (E (J 59 D) D)) D) D) (E (J 87 D) D)) (E (J 107 D) D)) D) D) (E (J 1955 D) D))) (E (J 21 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1469 : (State.search 119 144 19 5).Closed :=
  checkCertificate_sound cert_chunk1469 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1470 : Certificate := (P (P (P (S (State.search 7 8 23 6) chunk1414) D) (E (P (S (State.search 133 160 23 5) chunk1437) D) (E (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (P (P (P (P D D) (E (J 125 D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (P (P D (E (J 143 D) D)) D) D)) D) D) (E (J 37 (P (P (P D (E (J 339 D) D)) (E (J 547 D) D)) D)) D)) (E (J 41 (P D (E (J 1283 D) D))) D)) D) D) D)) D) D))) (E (S (State.search 119 144 19 5) chunk1469) (E (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (P D D) D)) D) D) D)) (E (P (P (P (P D (E (P D D) D)) D) D) (E (J 35 (P (P (P D (E (J 249 D) D)) D) (E (J 707 D) D))) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 39 (P (P D (E (J 659 D) D)) (E (J 2473 D) D))) D)) D) D) (E (J 49 D) D)) (E (J 57 D) D)) D) D) D)) D) (E (J 23 (P (P (P (P (P (P (P (P (P D (E (J 53 D) D)) D) (E (J 61 D) D)) D) D) (E (J 93 D) D)) (E (J 115 D) D)) D) D)) (E (J 23 D) D))) (E (P D (E (J 23 D) D)) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1470 : (State.search 7 8 17 6).Closed :=
  checkCertificate_sound cert_chunk1470 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1471 : Certificate := (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (P (P D (E D D)) D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (P (P D (E (J 75 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (P (P D D) (E (J 79 D) D)) D)) D) (E (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 87 D) D)) D) D) (E (J 95 D) D)) (E (J 99 D) D)) D) (E (J 107 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) D)) D) D) (E (J 101 D) D)) (E (J 105 D) D)) D) (E (J 115 D) D)) D) D) (E (J 137 D) D)) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1471 : (State.search 4277 5376 53 4).Closed :=
  checkCertificate_sound cert_chunk1471 _ (by decide +kernel)

end OddValuation17
