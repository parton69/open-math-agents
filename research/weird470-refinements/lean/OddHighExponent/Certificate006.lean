import OddHighExponent.Certificate005

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk48 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P D D) (E (P D D) D))) D) D) (E (P (P (P (P (P (P D (E (J 45 D) (E (J 45 D) D))) (E (J 47 D) (E (J 49 D) D))) D) (E (J 53 D) (E (J 57 D) D))) D) D) (E (P (P (P (P (P (P D (E (J 47 D) D)) (E (J 49 D) D)) D) (E (J 57 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P D D) (E (J 49 D) (E (J 51 D) D))) (E (J 53 D) (E (J 55 D) D))) D) (E (J 61 D) (E (J 63 D) D))) D) D) (E (J 89 D) (E (J 99 D) D))) (E (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 53 D) D)) (E (J 57 D) D)) D) (E (J 65 D) D)) D) D) (E (J 99 D) D)) D))) D) D) (E (J 27 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 63 D) (E (J 65 D) D))) D) D) (E (J 75 D) (E (J 79 D) D))) D) (E (J 89 D) (E (J 93 D) D))) (E (J 99 D) (E (J 105 D) D))) D) (E (J 131 D) (E (J 145 D) D))) D) D) (E (J 403 D) (E (J 679 D) D))) (E (J 3045 D) D))) (E (J 29 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 63 D) D)) D) D) (E (J 73 D) D)) D) D) (E (J 87 D) D)) D) (E (J 105 D) D)) (E (J 119 D) D)) D) (E (J 173 D) D)) D) D) (E (J 1489 D) D))) (E (J 29 (P D (E (J 1687 D) D))) D)))) D) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) (E (J 93 D) (E (J 95 D) D))) D) D) (E (J 107 D) (E (J 111 D) D))) (E (J 115 D) (E (J 119 D) D))) D) D) (E (J 147 D) (E (J 155 D) D))) D) D) (E (J 225 D) (E (J 249 D) D))) D) (E (J 399 D) (E (J 505 D) D))) (E (J 715 D) (E (J 1221 D) D))) D)) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) D)) D) (E (J 97 D) D)) D) D) (E (J 107 D) D)) (E (J 113 D) D)) D) (E (J 123 D) D)) D) D) (E (J 151 D) D)) (E (J 165 D) D)) D) D) (E (J 239 D) D)) D) D) (E (J 551 D) D)) D)) (E (J 43 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk48 : (State.search 5831 7200 19 3).Closed :=
  checkCertificate_sound cert_chunk48 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk49 : Certificate := (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P D D) (E (P D D) D))) (E (P (P D D) (E (J 39 D) (E (J 39 D) D))) (E (P (P (P D D) D) (E (J 41 D) D)) D))) D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 41 D) D)) D)) D) D) (E (P D D) D)))) D) (S (State.power 343 400 19 1 3) chunk47)) (E (S (State.search 5831 7200 19 3) chunk48) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 43 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 53 D) D)) (E (J 57 D) D)) D) (E (J 65 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 59 D) D)) (E (J 63 D) D)) D) (E (J 77 D) D)) D) D) (E (J 127 D) D)) D)) D) D) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 67 D) D)) (E (J 71 D) D)) D) D) (E (J 81 D) D)) D) D) (E (J 101 D) D)) D) (E (J 125 D) D)) (E (J 145 D) D)) D) (E (J 233 D) D)) D) D)) (E (J 33 (P D D)) D))) D) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 97 D) D)) D) (E (J 103 D) D)) D) D) (E (J 115 D) D)) (E (J 121 D) D)) D) (E (J 135 D) D)) D) D) (E (J 167 D) D)) (E (J 183 D) D)) D) D) (E (J 281 D) D)) D) D) (E (J 847 D) D)) D)) (E (J 49 D) D))) (E (P (P (P (P (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 129 D) D)) D)) D) D) (E (J 31 (P (P (P (P D D) (E (J 243 D) D)) D) D)) D)) D) (E (J 43 D) D)) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk49 : (State.search 343 400 17 4).Closed :=
  checkCertificate_sound cert_chunk49 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk50 : Certificate := (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) (E (P (P D D) D) D))) D) (E (P (P (P (P (P D (E (J 55 D) (E (J 55 D) D))) D) D) (E (J 63 D) (E (J 65 D) D))) D) (E (P (P (P (P (P D (E (J 57 D) D)) D) D) (E (J 65 D) D)) D) D))) (E (P (P (P (P (P (P (P D D) (E (J 59 D) (E (J 59 D) D))) D) D) (E (J 67 D) (E (J 69 D) D))) D) (E (J 77 D) (E (J 81 D) D))) (E (P (P (P (P (P (P (P D D) (E (J 61 D) D)) D) D) (E (J 71 D) D)) D) (E (J 81 D) D)) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 61 D) (E (J 61 D) D))) D) D) (E (J 69 D) (E (J 71 D) D))) D) D) (E (J 83 D) (E (J 85 D) D))) D) (E (J 97 D) (E (J 103 D) D))) (E (J 109 D) (E (J 117 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 63 D) D)) D) D) (E (J 73 D) D)) D) D) (E (J 87 D) D)) D) (E (J 105 D) D)) (E (J 119 D) D)) D) D))) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 85 D) (E (J 85 D) D))) (E (J 89 D) (E (J 91 D) D))) D) D) (E (J 105 D) (E (J 109 D) D))) D) D) (E (J 141 D) (E (J 151 D) D))) D) (E (J 195 D) (E (J 219 D) D))) (E (J 249 D) (E (J 293 D) D))) D) (E (J 703 D) (E (J 1403 D) D)))) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 75 D) D)) D) (E (J 81 D) D)) D) D) (E (J 91 D) D)) (E (J 97 D) D)) D) D) (E (J 119 D) D)) D) D) (E (J 165 D) D)) D) (E (J 243 D) D)) (E (J 335 D) D)) D) (E (J 2407 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk50 : (State.search 4459 5600 31 3).Closed :=
  checkCertificate_sound cert_chunk50 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk51 : Certificate := (P (P (P (P (S (State.search 4459 5600 31 3) chunk50) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 103 D) (E (J 105 D) D))) (E (J 109 D) (E (J 113 D) D))) D) D) (E (J 137 D) (E (J 145 D) D))) D) D) (E (J 205 D) (E (J 225 D) D))) D) (E (J 339 D) (E (J 413 D) D))) (E (J 543 D) (E (J 793 D) D))) D)) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 117 D) D)) (E (J 125 D) D)) D) D) (E (J 163 D) D)) D) D) (E (J 267 D) D)) D) (E (J 555 D) D)) (E (J 1445 D) D))) D))) D) D) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) D) (E (J 123 D) D)) (E (J 125 D) D)) D) (E (J 131 D) D)) (E (J 135 D) D)) D) (E (J 141 D) D)) D) D) D) (E (J 163 D) D)) D) D) (E (J 189 D) D)) D) (E (J 213 D) D)) D) D) (E (J 271 D) D)) (E (J 303 D) D)) D) (E (J 405 D) (E (J 445 D) D))) D) D) (E (J 981 D) (E (J 1323 D) D))) (E (J 2113 D) (E (J 5239 D) D)))) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 177 D) D)) D) (E (J 191 D) D)) D) D) D) (E (J 233 D) D)) D) D) (E (J 285 D) D)) D) (E (J 345 D) D)) D) D) (E (J 535 D) D)) (E (J 673 D) D)) D) (E (J 1525 D) D)) D)) (E (J 63 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk51 : (State.search 4459 5600 23 3).Closed :=
  checkCertificate_sound cert_chunk51 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk52 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 67 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 65 D) D)) (E (J 69 D) D)) D) D) (E (J 79 D) D)) D) D) (E (J 97 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 73 D) D)) D) D) (E (J 85 D) D)) D) D) (E (J 109 D) D)) D) (E (J 137 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 77 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) D) (E (J 111 D) D)) D) D) (E (J 151 D) D)) D) (E (J 213 D) D)) (E (J 277 D) D)) D) D)) D) D) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 111 D) D)) (E (J 115 D) D)) D) (E (J 127 D) D)) D) D) (E (J 157 D) D)) (E (J 171 D) D)) D) D) (E (J 255 D) D)) D) D) (E (J 641 D) D)) D)) (E (J 45 D) D))) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) D) (E (J 107 D) D)) D) D) (E (J 117 D) D)) D) (E (J 127 D) D)) D) D) (E (J 145 D) D)) (E (J 153 D) D)) D) (E (J 177 D) D)) D) D) (E (J 237 D) D)) (E (J 273 D) D)) D) D) (E (J 565 D) D)) D) D)) (E (J 51 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk52 : (State.search 57967 73200 29 3).Closed :=
  checkCertificate_sound cert_chunk52 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk53 : Certificate := (E (J 15 (P (P (P (S (State.search 4459 5600 23 3) chunk51) D) (E (J 115 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 235 D) D)) D) (E (J 239 D) D)) (E (J 241 D) D)) D) (E (J 245 D) D)) D) D) D) D) D) (E (J 261 D) D)) D) D) D) D) D) (E (J 283 D) D)) (E (J 287 D) D)) D) (E (J 295 D) D)) (E (J 301 D) D)) D) D) D) D) (E (J 329 D) D)) (E (J 335 D) D)) D) D) (E (J 359 D) D)) D) D) (E (J 387 D) D)) D) (E (J 411 D) D)) D) D) (E (J 455 D) D)) D) D) (E (J 513 D) D)) (E (J 537 D) D)) D) D) D) D) (E (J 725 D) D)) (E (J 785 D) D)) D) D) (E (J 1061 D) D)) D) (E (J 1421 D) D)) D) D) D) D) D)) (E (J 167 D) (E (J 171 D) D)))) (E (J 371 D) D))) (E (J 17 (P (P (P (P (P (S (State.search 57967 73200 29 3) chunk52) D) D) (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 333 D) D)) D) (E (J 375 D) D)) (E (J 399 D) D)) D) (E (J 467 D) D)) (E (J 513 D) D)) D) (E (J 647 D) D)) D) D) D) (E (J 1593 D) D)) D) D)) (E (J 99 D) D))) D) (E (J 325 D) (E (J 2275 D) D)))) (E (J 17 (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 233 D) D)) (E (J 315 D) D)) D) D)) D) D) (E (J 43 (P D D)) D)) (E (J 49 D) D)) D) D) (E (J 87 D) D)) D) (E (J 377 D) D))) (E (J 17 (P D (E (J 381 D) D))) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk53 : (State.power 343 400 13 1 3).Closed :=
  checkCertificate_sound cert_chunk53 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk54 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 71 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) D) (E (P (P (P (P D (E (J 85 D) D)) (E (J 89 D) D)) D) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) (E (J 113 D) D))) D) D) (E (J 139 D) (E (J 145 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 109 D) D)) (E (J 115 D) D)) D) D) (E (J 147 D) D)) D) D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 87 D) D)) D) D) (E (J 97 D) D)) (E (J 99 D) D)) D) (E (J 109 D) D)) D) D) (E (J 129 D) (E (J 135 D) D))) (E (J 139 D) (E (J 145 D) D))) D) D) (E (J 189 D) (E (J 203 D) D))) D) D) (E (J 345 D) (E (J 407 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 115 D) D)) D) D) (E (J 139 D) D)) (E (J 151 D) D)) D) D) (E (J 211 D) D)) D) D) (E (J 423 D) D)) D) D))) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 91 D) D)) D) (E (J 97 D) D)) D) D) (E (J 107 D) D)) (E (J 113 D) D)) D) (E (J 125 D) D)) D) D) (E (J 151 D) (E (J 157 D) D))) (E (J 165 D) (E (J 173 D) D))) D) D) (E (J 241 D) (E (J 263 D) D))) D) D) (E (J 559 D) (E (J 745 D) D))) D)) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 121 D) D)) D) (E (J 133 D) D)) D) D) (E (J 167 D) D)) (E (J 183 D) D)) D) D) (E (J 279 D) D)) D) D) (E (J 829 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk54 : (State.search 3773 4800 41 3).Closed :=
  checkCertificate_sound cert_chunk54 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk55 : Certificate := (P (P (P (P (P (P (S (State.search 3773 4800 41 3) chunk54) D) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 99 D) D)) D) D) D) (E (J 109 D) D)) D) D) (E (J 121 D) D)) D) (E (J 129 D) D)) D) D) (E (J 149 D) D)) (E (J 159 D) D)) D) (E (J 183 D) D)) D) D) (E (J 249 D) (E (J 267 D) D))) (E (J 289 D) (E (J 315 D) D))) D) D) (E (J 633 D) (E (J 815 D) D))) D) D)) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 167 D) D)) (E (J 179 D) D)) D) (E (J 211 D) D)) D) D) (E (J 303 D) D)) (E (J 363 D) D)) D) D) (E (J 1155 D) D)) D)) D))) D) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 135 D) D)) D) D) D) D) D) D) (E (J 157 D) D)) D) (E (J 165 D) D)) (E (J 169 D) D)) D) (E (J 181 D) D)) (E (J 187 D) D)) D) (E (J 203 D) D)) D) D) D) (E (J 249 D) D)) D) D) (E (J 311 D) D)) D) (E (J 383 D) D)) D) D) (E (J 631 D) D)) (E (J 831 D) D)) D) (E (J 2681 D) (E (J 6521 D) D)))) (E (J 69 (P (P (P (P (P (P (P (P (P D D) D) (E (J 453 D) D)) D) (E (J 623 D) D)) D) D) (E (J 1739 D) D)) (E (J 5151 D) D))) D))) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 155 D) D)) (E (J 157 D) D)) D) D) D) D) (E (J 169 D) D)) (E (J 173 D) D)) D) D) (E (J 183 D) D)) D) (E (J 193 D) D)) D) D) D) D) D) D) (E (J 237 D) D)) D) (E (J 255 D) D)) (E (J 267 D) D)) D) (E (J 295 D) D)) (E (J 313 D) D)) D) (E (J 359 D) D)) D) D) D) (E (J 537 D) D)) D) D) (E (J 943 D) D)) D) (E (J 2191 D) D)) D)) (E (J 83 (P (P (P (P D D) (E (J 1403 D) D)) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk55 : (State.search 3773 4800 29 3).Closed :=
  checkCertificate_sound cert_chunk55 _ (by decide +kernel)

end OddHighExponent
