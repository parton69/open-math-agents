import OddHighExponent.Certificate003

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk32 : Certificate := (E (P (P (S (State.search 833 1026 23 3) chunk30) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 75 D) (E (J 77 D) D))) D) D) (E (J 85 D) (E (J 87 D) D))) (E (J 89 D) (E (J 91 D) D))) D) D) (E (J 107 D) (E (J 111 D) D))) D) D) (E (J 143 D) (E (J 153 D) D))) D) (E (J 199 D) (E (J 223 D) (E (J 223 D) D)))) (E (J 255 D) (E (J 301 D) (E (J 301 D) D)))) D) (E (J 751 D) (E (J 1611 D) (E (J 1663 D) D))))) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 85 D) D)) (E (J 87 D) D)) D) (E (J 95 D) D)) D) D) (E (J 109 D) D)) (E (J 117 D) D)) D) D) (E (J 149 D) (E (J 157 D) D))) D) D) (E (J 231 D) (E (J 257 D) D))) D) (E (J 419 D) (E (J 539 D) D))) (E (J 785 D) (E (J 1443 D) D))) D)) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) D)) (E (J 89 D) D)) D) (E (J 95 D) D)) D) D) (E (J 111 D) D)) (E (J 119 D) D)) D) D) (E (J 153 D) D)) D) D) (E (J 239 D) D)) D) (E (J 445 D) D)) (E (J 881 D) D))) (E (J 39 D) D))))) (E (S (State.search 14161 17499 19 3) chunk31) (E (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 47 D) D)) (E (J 49 D) D)) D) (E (J 57 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 53 D) D)) (E (J 55 D) D)) D) (E (J 65 D) D)) D) D) (E (J 97 D) D)) D)) D) D) (E (J 29 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 69 D) D)) D) D) (E (J 81 D) D)) D) (E (J 97 D) D)) (E (J 109 D) D)) D) (E (J 151 D) D)) D) D) (E (J 653 D) D))) (E (J 31 D) D))) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) (E (J 103 D) D)) D) D) (E (J 121 D) D)) (E (J 129 D) D)) D) D) (E (J 171 D) D)) D) D) (E (J 285 D) D)) D) (E (J 643 D) D)) (E (J 2233 D) D))) (E (J 45 D) D))) (E (P (P (P (P D D) (E (J 29 D) D)) D) (E (J 39 D) D)) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk32 : (State.power 49 57 17 1 3).Closed :=
  checkCertificate_sound cert_chunk32 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk33 : Certificate := (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 55 D) (E (J 55 D) D))) D) (E (P (P (P (P D D) D) (E (J 55 D) D)) D) D))) (E (P (P (P (P (P D D) D) (E (J 57 D) (E (J 59 D) D))) D) (E (J 65 D) (E (J 67 D) D))) (E (P (P (P (P (P D D) D) (E (J 59 D) D)) D) (E (J 67 D) D)) D))) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) (E (J 59 D) D))) D) D) (E (J 67 D) (E (J 71 D) D))) D) (E (J 79 D) (E (J 81 D) D))) (E (J 85 D) (E (J 91 D) D))) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 61 D) D)) D) D) (E (J 71 D) D)) D) (E (J 83 D) D)) (E (J 91 D) D)) D) (E (P (P D (E (J 91 D) D)) D) D)))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 69 D) (E (J 71 D) D))) (E (J 73 D) (E (J 73 D) D))) D) D) (E (J 83 D) (E (J 87 D) D))) D) D) (E (J 105 D) (E (J 109 D) D))) D) (E (J 131 D) (E (J 141 D) D))) (E (J 153 D) (E (J 169 D) (E (J 169 D) D)))) D) (E (J 255 D) (E (J 311 D) (E (J 313 D) D)))) D) D) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 75 D) D)) (E (J 77 D) D)) D) D) (E (J 91 D) D)) D) D) (E (J 117 D) D)) D) (E (J 151 D) (E (J 165 D) D))) (E (J 181 D) (E (J 203 D) D))) D) (E (J 343 D) (E (J 453 D) D))) D)) (E (J 33 (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) D) (E (J 151 D) D)) (E (J 183 D) D)) D) (E (J 345 D) D)) D)) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk33 : (State.search 637 798 31 3).Closed :=
  checkCertificate_sound cert_chunk33 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk34 : Certificate := (P (P (P (P (S (State.search 637 798 31 3) chunk33) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) (E (J 75 D) D))) D) D) (E (J 81 D) (E (J 83 D) D))) (E (J 85 D) (E (J 87 D) D))) D) D) (E (J 103 D) (E (J 105 D) D))) D) D) (E (J 135 D) (E (J 143 D) D))) D) (E (J 183 D) (E (J 203 D) D))) (E (J 229 D) (E (J 265 D) (E (J 267 D) D)))) D) (E (J 563 D) (E (J 941 D) (E (J 959 D) D)))) D)) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 79 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) D) (E (J 115 D) D)) D) D) (E (J 159 D) D)) D) (E (J 231 D) (E (J 265 D) D))) (E (J 313 D) (E (J 381 D) D))) D) (E (J 1601 D) D))) (E (J 35 (P (P (P (P (P (P (P (P (P D (E (J 117 D) D)) D) D) (E (J 161 D) D)) D) (E (J 235 D) D)) (E (J 317 D) D)) D) (E (J 1709 D) D))) D)))) D) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 105 D) (E (J 105 D) D))) D) D) D) (E (J 115 D) (E (J 117 D) D))) D) D) (E (J 127 D) (E (J 129 D) D))) D) (E (J 139 D) (E (J 141 D) D))) D) D) (E (J 161 D) (E (J 167 D) D))) (E (J 171 D) (E (J 179 D) D))) D) (E (J 201 D) (E (J 211 D) D))) D) D) (E (J 283 D) (E (J 307 D) D))) (E (J 335 D) (E (J 371 D) D))) D) D) (E (J 915 D) (E (J 1347 D) D))) D)) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 113 D) D)) (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 123 D) D)) D) (E (J 129 D) D)) D) D) D) (E (J 147 D) D)) D) D) (E (J 167 D) D)) D) (E (J 185 D) D)) D) D) (E (J 229 D) D)) (E (J 251 D) D)) D) (E (J 317 D) D)) D) D) (E (J 583 D) D)) (E (J 857 D) D)) D)) (E (J 55 (P (P (P (P (P (P D (E (J 325 D) D)) D) D) (E (J 611 D) D)) (E (J 919 D) D)) D)) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk34 : (State.search 637 798 23 3).Closed :=
  checkCertificate_sound cert_chunk34 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk35 : Certificate := (E (J 89 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 183 D) D)) D) D) (E (J 189 D) D)) D) D) (E (J 197 D) D)) D) (E (J 203 D) D)) D) D) (E (J 213 D) D)) D) D) (E (J 225 D) D)) (E (J 229 D) D)) D) D) D) D) (E (J 257 D) D)) (E (J 265 D) D)) D) D) (E (J 289 D) D)) D) (E (J 311 D) D)) D) D) D) D) D) D) (E (J 447 D) (E (J 463 D) D))) D) (E (J 521 D) (E (J 545 D) D))) (E (J 571 D) (E (J 601 D) D))) D) (E (J 719 D) (E (J 771 D) D))) (E (J 835 D) (E (J 909 D) D))) D) (E (J 1259 D) (E (J 1453 D) D))) D) D) D)) (E (J 117 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 271 D) D)) D) D) D) D) D) (E (J 293 D) D)) (E (J 297 D) D)) D) (E (J 307 D) D)) (E (J 313 D) D)) D) D) D) D) (E (J 343 D) D)) (E (J 351 D) D)) D) D) (E (J 375 D) D)) D) D) (E (J 407 D) D)) D) (E (J 433 D) D)) D) D) (E (J 483 D) D)) D) D) (E (J 549 D) D)) (E (J 577 D) D)) D) D) D) D) (E (J 797 D) D)) (E (J 869 D) D)) D) D) (E (J 1223 D) D)) D) (E (J 1727 D) D)) D) D) D) D)) (E (J 119 D) (E (J 119 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk35 : (State.power 637 798 19 1 2).Closed :=
  checkCertificate_sound cert_chunk35 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk36 : Certificate := (E (J 191 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 387 D) D)) D) (E (J 391 D) D)) D) D) (E (J 399 D) D)) D) D) (E (J 405 D) D)) D) D) D) (E (J 415 D) D)) D) D) (E (J 423 D) D)) D) (E (J 429 D) D)) (E (J 433 D) D)) D) D) D) D) (E (J 449 D) D)) D) D) (E (J 461 D) D)) D) D) D) D) D) D) (E (J 491 D) D)) D) (E (J 501 D) D)) (E (J 505 D) D)) D) (E (J 517 D) D)) D) D) D) D) D) D) (E (J 563 D) D)) D) D) D) D) (E (J 603 D) D)) (E (J 613 D) D)) D) (E (J 631 D) D)) D) D) (E (J 665 D) D)) (E (J 677 D) D)) D) D) (E (J 719 D) D)) D) D) (E (J 769 D) D)) D) D) (E (J 827 D) D)) D) D) D) D) (E (J 957 D) D)) (E (J 991 D) D)) D) D) (E (J 1109 D) D)) D) (E (J 1209 D) D)) (E (J 1267 D) D)) D) (E (J 1407 D) D)) D) D) D) D) D) (E (J 2189 D) D)) D) D) D) D) D) (E (J 5807 D) D)) (E (J 8235 D) D)) D) (E (J 59703 D) D))) (E (J 519 D) (E (J 577 D) (E (J 581 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk36 : (State.power 637 798 17 1 2).Closed :=
  checkCertificate_sound cert_chunk36 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk37 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 57 D) D)) D) D) (E (P D D) D))) D) (E (P (P (P (P (P (P (P D D) D) (E (J 65 D) D)) D) D) (E (J 77 D) (E (J 81 D) D))) D) (E (P (P (P (P (P D (E (J 67 D) D)) D) D) (E (J 81 D) D)) D) D))) (E (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) D) D) (E (J 71 D) D)) D) D) (E (J 85 D) (E (J 89 D) D))) D) (E (J 101 D) (E (J 107 D) D))) (E (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 89 D) D)) D) (E (J 109 D) D)) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 75 D) D)) D) D) (E (J 87 D) D)) D) D) (E (J 109 D) (E (J 115 D) D))) D) (E (J 139 D) (E (J 149 D) D))) (E (J 163 D) (E (J 181 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 79 D) D)) D) D) (E (J 93 D) D)) D) D) (E (J 119 D) D)) D) (E (J 153 D) D)) (E (J 185 D) D)) D) D))) D) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 87 D) D)) (E (J 89 D) D)) D) (E (J 97 D) D)) D) D) (E (J 113 D) D)) (E (J 119 D) D)) D) D) (E (J 155 D) (E (J 165 D) D))) D) D) (E (J 245 D) (E (J 275 D) D))) D) (E (J 469 D) (E (J 625 D) D))) (E (J 983 D) (E (J 2289 D) D)))) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 107 D) D)) D) D) (E (J 127 D) D)) (E (J 137 D) D)) D) D) (E (J 185 D) D)) D) D) (E (J 327 D) D)) D) (E (J 895 D) D)) (E (J 101411 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk37 : (State.search 8281 10431 31 3).Closed :=
  checkCertificate_sound cert_chunk37 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk38 : Certificate := (P (P (P (P (P (P (S (State.search 8281 10431 31 3) chunk37) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) D)) D) (E (J 95 D) D)) D) D) (E (J 107 D) D)) (E (J 111 D) D)) D) (E (J 123 D) D)) D) D) (E (J 149 D) D)) (E (J 161 D) D)) D) D) (E (J 233 D) (E (J 255 D) D))) D) D) (E (J 523 D) (E (J 681 D) D))) D)) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 143 D) D)) D) D) (E (J 179 D) D)) (E (J 199 D) D)) D) D) (E (J 319 D) D)) D) D) (E (J 1315 D) D))) D))) D) D) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 141 D) D)) D) D) (E (J 149 D) D)) D) (E (J 155 D) D)) D) D) D) D) D) D) (E (J 181 D) D)) D) (E (J 193 D) D)) (E (J 199 D) D)) D) (E (J 215 D) D)) (E (J 225 D) D)) D) (E (J 247 D) D)) D) D) D) (E (J 319 D) D)) D) D) (E (J 429 D) D)) D) (E (J 579 D) D)) D) D) (E (J 1431 D) D)) (E (J 3147 D) D))) (E (J 79 (P D D)) (E (J 79 D) D)))) D) (E (J 179 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 627 D) D)) D) D) D) D) (E (J 699 D) D)) (E (J 717 D) D)) D) D) (E (J 777 D) D)) D) (E (J 823 D) D)) (E (J 851 D) D)) D) (E (J 911 D) D)) D) D) D) D) D) (E (J 1187 D) D)) D) D) D) D) D) (E (J 1793 D) D)) (E (J 1971 D) D)) D) (E (J 2485 D) D)) (E (J 2869 D) D)) D) D) D) D) (E (J 16469 D) D))) (E (J 339 D) (E (J 355 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk38 : (State.search 8281 10431 19 3).Closed :=
  checkCertificate_sound cert_chunk38 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk39 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 59 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 67 D) D)) D) D) (E (J 81 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 63 D) D)) D) D) (E (J 73 D) D)) D) D) (E (J 89 D) D)) D) (E (J 107 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 73 D) D)) (E (J 77 D) D)) D) D) (E (J 89 D) D)) D) D) (E (J 115 D) D)) D) (E (J 147 D) D)) (E (J 175 D) D)) D) D)) D) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) (E (J 101 D) D)) D) D) (E (J 119 D) D)) (E (J 127 D) D)) D) D) (E (J 167 D) D)) D) D) (E (J 275 D) D)) D) (E (J 585 D) D)) (E (J 1675 D) D))) D)) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) D) (E (J 99 D) D)) D) D) (E (J 111 D) D)) (E (J 117 D) D)) D) (E (J 129 D) D)) D) D) (E (J 159 D) D)) (E (J 173 D) D)) D) D) (E (J 259 D) D)) D) D) (E (J 671 D) D)) D)) D)) D) D) (E (J 71 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 275 D) D)) D) D) D) (E (J 369 D) D)) D) D) (E (J 523 D) D)) D) (E (J 765 D) D)) D) D) (E (J 3595 D) D))) (E (J 81 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk39 : (State.search 107653 135660 23 3).Closed :=
  checkCertificate_sound cert_chunk39 _ (by decide +kernel)

end OddHighExponent
