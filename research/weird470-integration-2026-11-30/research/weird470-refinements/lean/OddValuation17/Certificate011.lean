import OddValuation17.Certificate010

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk88 : Certificate := (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) (E (J 93 D) D))) D) (E (J 97 D) (E (J 99 D) D))) D) D) (E (J 109 D) (E (J 111 D) D))) (E (J 113 D) (E (J 115 D) D))) D) (E (J 125 D) (E (J 129 D) D))) D) D) (E (J 153 D) (E (J 159 D) D))) (E (J 167 D) (E (J 175 D) D))) D) D) (E (J 245 D) (E (J 267 D) D))) D) D) (E (J 581 D) (E (J 783 D) (E (J 789 D) D)))) D)) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 99 D) D)) D) (E (J 105 D) D)) D) D) (E (J 117 D) D)) (E (J 123 D) D)) D) (E (J 137 D) D)) D) D) (E (J 171 D) D)) (E (J 189 D) D)) D) D) (E (J 297 D) (E (J 331 D) D))) D) D) (E (J 993 D) (E (J 1773 D) D))) D)) (E (J 43 (P (P (P (P (P (P (P (P (P (P D D) (E (J 173 D) D)) (E (J 191 D) D)) D) D) (E (J 299 D) D)) D) D) (E (J 1011 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk88 : (State.power 539 684 37 1 2).Closed :=
  checkCertificate_sound cert_chunk88 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk89 : Certificate := (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) (E (J 117 D) D))) (E (J 119 D) (E (J 119 D) D))) D) (E (J 125 D) (E (J 125 D) D))) (E (J 127 D) (E (J 129 D) D))) D) (E (J 135 D) (E (J 135 D) D))) D) D) D) (E (J 153 D) (E (J 155 D) D))) D) D) (E (J 175 D) (E (J 179 D) D))) D) (E (J 195 D) (E (J 201 D) D))) D) D) (E (J 245 D) (E (J 255 D) D))) (E (J 269 D) (E (J 285 D) D))) D) (E (J 347 D) (E (J 375 D) D))) D) D) (E (J 699 D) (E (J 857 D) D))) (E (J 1131 D) (E (J 1663 D) D))) D)) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 127 D) D)) D) (E (J 131 D) D)) (E (J 135 D) D)) D) (E (J 141 D) D)) (E (J 145 D) D)) D) (E (J 155 D) D)) D) D) D) (E (J 181 D) D)) D) D) (E (J 211 D) D)) D) (E (J 243 D) D)) D) D) (E (J 325 D) D)) (E (J 371 D) D)) D) (E (J 535 D) D)) D) D) (E (J 2363 D) (E (J 6305 D) D)))) (E (J 59 (P (P (P (P (P (P (P (P (P D D) D) (E (J 327 D) D)) (E (J 375 D) D)) D) (E (J 545 D) D)) D) D) (E (J 2561 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk89 : (State.power 539 684 31 1 2).Closed :=
  checkCertificate_sound cert_chunk89 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk90 : Certificate := (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 129 D) (E (J 131 D) D))) D) D) D) D) D) D) (E (J 149 D) (E (J 149 D) D))) D) (E (J 155 D) (E (J 157 D) D))) (E (J 159 D) (E (J 163 D) D))) D) (E (J 169 D) (E (J 173 D) D))) (E (J 175 D) (E (J 179 D) D))) D) (E (J 189 D) (E (J 193 D) D))) D) D) D) (E (J 229 D) (E (J 235 D) D))) D) D) (E (J 281 D) (E (J 293 D) D))) D) (E (J 337 D) (E (J 357 D) D))) D) D) (E (J 517 D) (E (J 571 D) D))) (E (J 643 D) (E (J 737 D) D))) D) (E (J 1383 D) (E (J 1985 D) D))) D)) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 141 D) D)) D) D) (E (J 147 D) D)) D) (E (J 153 D) D)) D) D) D) D) D) D) (E (J 179 D) D)) D) (E (J 189 D) D)) (E (J 197 D) D)) D) (E (J 211 D) D)) (E (J 219 D) D)) D) (E (J 241 D) D)) D) D) D) (E (J 311 D) D)) D) D) (E (J 413 D) D)) D) (E (J 551 D) D)) D) D) (E (J 1275 D) D)) (E (J 2479 D) D)) D)) (E (J 69 (P (P (P (P (P (P D D) (E (J 565 D) D)) D) D) (E (J 1343 D) D)) (E (J 2749 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk90 : (State.power 539 684 29 1 2).Closed :=
  checkCertificate_sound cert_chunk90 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk91 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 297 D) D)) (E (J 301 D) D)) D) (E (J 305 D) D)) D) D) (E (J 313 D) D)) (E (J 315 D) D)) D) D) (E (J 323 D) D)) D) D) (E (J 333 D) D)) D) D) (E (J 343 D) D)) D) D) D) D) (E (J 365 D) D)) (E (J 369 D) D)) D) D) (E (J 385 D) D)) D) (E (J 395 D) D)) (E (J 401 D) D)) D) (E (J 415 D) D)) D) D) D) D) D) (E (J 465 D) D)) D) D) D) D) D) (E (J 535 D) D)) (E (J 549 D) D)) D) (E (J 583 D) D)) (E (J 603 D) D)) D) D) D) D) (E (J 729 D) D)) (E (J 763 D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk91 : (State.search 12397 16416 175 2).Closed :=
  checkCertificate_sound cert_chunk91 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk92 : Certificate := (E (J 143 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 12397 16416 175 2) chunk91) (E (J 895 D) D)) D) D) (E (J 1099 D) D)) D) (E (J 1309 D) D)) D) D) (E (J 1883 D) (E (J 2037 D) D))) D) D) (E (J 3579 D) (E (J 4239 D) D))) (E (J 5231 D) (E (J 6831 D) D))) D) D)) (E (J 195 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 601 D) D)) D) D) D) D) (E (J 647 D) D)) (E (J 659 D) D)) D) (E (J 681 D) D)) D) D) (E (J 721 D) D)) (E (J 735 D) D)) D) D) (E (J 783 D) D)) D) D) (E (J 843 D) D)) D) D) (E (J 913 D) D)) D) D) D) D) (E (J 1075 D) D)) (E (J 1117 D) D)) D) D) (E (J 1269 D) D)) D) (E (J 1403 D) D)) (E (J 1481 D) D)) D) (E (J 1677 D) D)) D) D) D) D) D) (E (J 2923 D) D)) D) D) D) D) D) (E (J 17353 D) D)) (E (J 145733 D) D))) (E (J 199 D) (E (J 199 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk92 : (State.power 539 684 23 1 2).Closed :=
  checkCertificate_sound cert_chunk92 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk93 : Certificate := (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) (E (J 75 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 85 D) D)) D) (E (J 91 D) (E (J 93 D) D))) D) D) (E (P (P (P (P D D) (E (J 95 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 87 D) D)) (E (J 89 D) D)) D) (E (J 97 D) (E (J 99 D) D))) D) D) (E (J 113 D) (E (J 117 D) D))) (E (P (P (P (P (P D D) (E (J 99 D) D)) D) D) (E (J 117 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 93 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) (E (J 119 D) (E (J 121 D) D))) D) D) (E (J 143 D) (E (J 149 D) D))) (E (J 155 D) (E (J 163 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 107 D) D)) (E (J 113 D) D)) D) (E (J 123 D) D)) D) D) (E (J 151 D) D)) (E (J 165 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk93 : (State.search 5929 7581 53 3).Closed :=
  checkCertificate_sound cert_chunk93 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk94 : Certificate := (P (P (P (P (P (S (State.search 5929 7581 53 3) chunk93) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 113 D) D)) D) (E (J 121 D) D)) D) D) (E (J 137 D) D)) (E (J 145 D) (E (J 149 D) D))) D) (E (J 165 D) (E (J 171 D) D))) D) D) (E (J 217 D) (E (J 231 D) D))) (E (J 247 D) (E (J 267 D) D))) D) D) (E (J 465 D) (E (J 555 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 127 D) D)) D) D) (E (J 147 D) D)) (E (J 155 D) D)) D) (E (J 179 D) D)) D) D) (E (J 241 D) D)) (E (J 279 D) D)) D) D) (E (J 587 D) D)) D) D) D))) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 107 D) D)) (E (J 109 D) D)) D) (E (J 115 D) D)) D) D) D) (E (J 129 D) D)) D) D) (E (J 143 D) D)) D) (E (J 157 D) D)) D) D) (E (J 189 D) (E (J 195 D) D))) (E (J 203 D) (E (J 211 D) D))) D) (E (J 245 D) (E (J 257 D) D))) D) D) (E (J 377 D) (E (J 419 D) D))) (E (J 477 D) (E (J 551 D) D))) D) D) (E (J 4741 D) D))) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 155 D) D)) D) (E (J 173 D) D)) D) D) (E (J 209 D) D)) (E (J 227 D) D)) D) (E (J 281 D) D)) D) D) (E (J 473 D) D)) (E (J 637 D) D)) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk94 : (State.search 5929 7581 43 3).Closed :=
  checkCertificate_sound cert_chunk94 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk95 : Certificate := (P (P (P (S (State.search 5929 7581 43 3) chunk94) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) (E (J 125 D) D)) D) (E (J 133 D) D)) D) D) D) (E (J 151 D) D)) D) D) (E (J 171 D) D)) D) (E (J 191 D) D)) D) D) (E (J 239 D) (E (J 249 D) D))) (E (J 263 D) (E (J 277 D) D))) D) (E (J 335 D) (E (J 361 D) D))) D) D) (E (J 651 D) (E (J 787 D) D))) (E (J 1011 D) (E (J 1417 D) D))) D)) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 165 D) D)) D) D) (E (J 191 D) D)) D) (E (J 215 D) D)) D) D) (E (J 277 D) D)) (E (J 309 D) D)) D) (E (J 417 D) D)) D) D) (E (J 1047 D) D)) (E (J 2455 D) D))) D))) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 135 D) D)) D) D) D) D) D) D) (E (J 155 D) D)) D) (E (J 163 D) D)) (E (J 169 D) D)) D) (E (J 179 D) D)) (E (J 185 D) D)) D) (E (J 201 D) D)) D) D) D) (E (J 247 D) D)) D) D) (E (J 307 D) D)) D) (E (J 377 D) D)) D) D) (E (J 617 D) (E (J 697 D) D))) (E (J 807 D) (E (J 959 D) D))) D) (E (J 2443 D) (E (J 5271 D) D)))) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 235 D) D)) D) D) D) (E (J 299 D) D)) D) D) (E (J 393 D) D)) D) (E (J 517 D) D)) D) D) (E (J 1101 D) D)) (E (J 1897 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk95 : (State.search 5929 7581 37 3).Closed :=
  checkCertificate_sound cert_chunk95 _ (by decide +kernel)

end OddValuation17
