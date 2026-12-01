import OddValuation17.Certificate124

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1000 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 95 D) D)) D) D) (E (J 101 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 113 D) D)) D) (E (J 123 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 99 D) D)) D) D) D) (E (J 109 D) D)) D) D) (E (J 119 D) D)) D) (E (J 129 D) D)) D) D) (E (J 149 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 107 D) D)) D) D) D) (E (J 119 D) D)) D) D) (E (J 133 D) D)) D) (E (J 143 D) D)) D) D) (E (J 169 D) D)) (E (J 181 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1000 : (State.search 97865 126084 67 3).Closed :=
  checkCertificate_sound cert_chunk1000 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1001 : Certificate := (P (P (P (P (P (P (P (S (State.search 97865 126084 67 3) chunk1000) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 113 D) D)) D) (E (J 119 D) D)) (E (J 121 D) D)) D) (E (J 127 D) D)) D) D) D) (E (J 145 D) D)) D) D) (E (J 163 D) D)) D) (E (J 181 D) D)) D) D) (E (J 223 D) D)) (E (J 245 D) D)) D) (E (J 307 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 121 D) D)) D) (E (J 127 D) D)) (E (J 129 D) D)) D) (E (J 137 D) D)) D) D) D) (E (J 157 D) D)) D) D) (E (J 181 D) D)) D) (E (J 203 D) D)) D) D) (E (J 255 D) D)) (E (J 283 D) D)) D) (E (J 369 D) D)) D) D) (E (J 797 D) D)) D)) D) D) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 153 D) D)) (E (J 157 D) D)) D) (E (J 167 D) D)) (E (J 173 D) D)) D) (E (J 185 D) D)) D) D) D) (E (J 223 D) D)) D) D) (E (J 273 D) D)) D) (E (J 327 D) D)) D) D) (E (J 493 D) D)) (E (J 607 D) D)) D) (E (J 1225 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1001 : (State.search 97865 126084 53 3).Closed :=
  checkCertificate_sound cert_chunk1001 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1002 : Certificate := (P (P (P (P (P (P (S (State.search 97865 126084 53 3) chunk1001) D) D) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 223 D) D)) D) (E (J 241 D) D)) (E (J 251 D) D)) D) (E (J 277 D) D)) (E (J 293 D) D)) D) (E (J 331 D) D)) D) D) D) (E (J 477 D) D)) D) D) (E (J 773 D) D)) D) (E (J 1447 D) D)) D) D)) D)) D) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 395 D) D)) D) (E (J 453 D) D)) (E (J 491 D) D)) D) (E (J 597 D) D)) (E (J 675 D) D)) D) (E (J 929 D) D)) D) D) D) (E (J 6253 D) D))) D)) (E (J 97 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 707 D) D)) D) (E (J 915 D) D)) (E (J 1083 D) D)) D) (E (J 1775 D) D)) (E (J 2681 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1002 : (State.search 97865 126084 41 3).Closed :=
  checkCertificate_sound cert_chunk1002 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1003 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (P (P (P (P (P D D) (E (J 127 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 131 D) D)) (E (J 135 D) D)) D) (E (J 143 D) D)) D) D) D) (E (J 163 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 143 D) D)) (E (J 147 D) D)) D) (E (J 155 D) D)) D) D) D) (E (J 181 D) D)) D) D) (E (J 213 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 157 D) D)) D) (E (J 167 D) D)) (E (J 173 D) D)) D) (E (J 185 D) D)) D) D) D) (E (J 223 D) D)) D) D) (E (J 273 D) D)) D) (E (J 327 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 167 D) D)) D) (E (J 179 D) D)) (E (J 185 D) D)) D) (E (J 199 D) D)) D) D) D) (E (J 245 D) D)) D) D) (E (J 305 D) D)) D) (E (J 373 D) D)) D) D) (E (J 605 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1003 : (State.search 81995 106176 71 3).Closed :=
  checkCertificate_sound cert_chunk1003 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1004 : Certificate := (P (P (P (P (P (P (S (State.search 81995 106176 71 3) chunk1003) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 189 D) D)) (E (J 195 D) D)) D) (E (J 209 D) D)) (E (J 219 D) D)) D) (E (J 239 D) D)) D) D) D) (E (J 307 D) D)) D) D) (E (J 407 D) D)) D) (E (J 541 D) D)) D) D) (E (J 1217 D) D)) (E (J 2267 D) D)) D) D)) D) D) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 239 D) D)) D) (E (J 259 D) D)) (E (J 271 D) D)) D) (E (J 301 D) D)) (E (J 319 D) D)) D) (E (J 367 D) D)) D) D) D) (E (J 553 D) D)) D) D) (E (J 993 D) D)) D) (E (J 2481 D) D)) D)) D)) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 275 D) D)) D) (E (J 303 D) D)) (E (J 319 D) D)) D) (E (J 361 D) D)) (E (J 387 D) D)) D) (E (J 459 D) D)) D) D) D) (E (J 791 D) D)) D) D) (E (J 2179 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1004 : (State.search 81995 106176 59 3).Closed :=
  checkCertificate_sound cert_chunk1004 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1005 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) D) (E (P (P (P (P (P (P D (E (J 165 D) D)) D) (E (J 177 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 183 D) D)) (E (J 189 D) D)) D) (E (J 205 D) D)) D) D) D) (E (J 253 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 191 D) D)) D) (E (J 205 D) D)) (E (J 215 D) D)) D) (E (J 235 D) D)) D) D) D) (E (J 299 D) D)) D) D) (E (J 395 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 229 D) D)) (E (J 239 D) D)) D) (E (J 261 D) D)) (E (J 275 D) D)) D) (E (J 309 D) D)) D) D) D) (E (J 433 D) D)) D) D) (E (J 663 D) D)) D) (E (J 1105 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1005 : (State.search 76705 99540 73 3).Closed :=
  checkCertificate_sound cert_chunk1005 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1006 : Certificate := (P (P (P (P (P (P (S (State.search 76705 99540 73 3) chunk1005) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 251 D) D)) (E (J 263 D) D)) D) (E (J 291 D) D)) (E (J 307 D) D)) D) (E (J 351 D) D)) D) D) D) (E (J 517 D) D)) D) D) (E (J 887 D) D)) D) (E (J 1907 D) D)) D)) D)) D) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 289 D) D)) D) (E (J 317 D) D)) (E (J 335 D) D)) D) (E (J 383 D) D)) (E (J 413 D) D)) D) (E (J 495 D) D)) D) D) D) (E (J 907 D) D)) D) D) (E (J 3353 D) D)) D)) D)) D) D) (E (J 91 (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 495 D) D)) D) (E (J 589 D) D)) (E (J 655 D) D)) D) (E (J 857 D) D)) (E (J 1023 D) D)) D) (E (J 1747 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1006 : (State.search 76705 99540 61 3).Closed :=
  checkCertificate_sound cert_chunk1006 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1007 : Certificate := (P (P (P (P (P (P (S (State.search 2645 3318 41 4) chunk999) D) (E (P (S (State.search 97865 126084 41 3) chunk1002) D) D)) D) D) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 81995 106176 59 3) chunk1004) D) D) (E (J 93 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 575 D) D)) D) (E (J 705 D) D)) (E (J 801 D) D)) D) (E (J 1125 D) D)) (E (J 1433 D) D)) D) (E (J 3405 D) D)) D)) D)) D) D) (E (J 121 (P D D)) D)) D) (E (J 159 D) D)) (E (J 193 D) D)) D) (E (J 387 D) (E (J 535 D) D))) D)) (E (J 33 (P (P (P D D) (E (J 637 D) D)) D)) D))) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 76705 99540 61 3) chunk1006) (E (J 95 (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 679 D) D)) D) (E (J 869 D) D)) (E (J 1021 D) D)) D) (E (J 1611 D) D)) (E (J 2325 D) D)) D) (E (J 38783 D) D))) D)) D) D) (E (J 117 (P (P D D) D)) D)) D) D) (E (J 165 D) D)) D) (E (J 243 D) D)) (E (J 333 D) D)) D) (E (J 2373 D) D))) (E (J 37 (P D D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1007 : (State.search 2645 3318 29 4).Closed :=
  checkCertificate_sound cert_chunk1007 _ (by decide +kernel)

end OddValuation17
