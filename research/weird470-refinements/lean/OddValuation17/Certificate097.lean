import OddValuation17.Certificate096

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk776 : Certificate := (P (P (P (P (P (P (S (State.search 26257 34048 59 3) chunk775) D) D) (E (J 107 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 295 D) D)) D) D) (E (J 313 D) D)) D) (E (J 329 D) D)) D) D) (E (J 357 D) D)) D) D) (E (J 391 D) D)) (E (J 405 D) D)) D) D) D) D) (E (J 503 D) D)) (E (J 531 D) D)) D) D) (E (J 647 D) D)) D) (E (J 763 D) D)) D) D) D) D) D) D) (E (J 2935 D) D)) D) (E (J 53219 D) D))) D)) D) D) (E (J 145 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 781 D) D)) (E (J 819 D) D)) D) D) (E (J 973 D) D)) D) D) (E (J 1219 D) D)) D) (E (J 1483 D) D)) D) D) (E (J 2269 D) D)) D) D) (E (J 5281 D) D)) (E (J 9899 D) D)) D)) (E (J 157 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk776 : (State.search 26257 34048 47 3).Closed :=
  checkCertificate_sound cert_chunk776 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk777 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (S (State.search 847 1064 53 4) chunk761) D) D) (E (P (P (P (P (P (S (State.search 39809 51072 59 3) chunk762) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 103 D) D)) D) D) D) (E (J 115 D) D)) D) D) (E (J 127 D) D)) D) (E (J 137 D) D)) D) D) (E (J 159 D) D)) (E (J 171 D) D)) D) (E (J 199 D) D)) D) D) (E (J 279 D) D)) (E (J 329 D) D)) D) D) D)) D) D) D)) D) (E (P (S (State.search 36421 46816 47 3) chunk764) D) D)) (E (S (State.search 34727 44688 43 3) chunk767) (E (P (P D D) (E (J 83 D) D)) D))) D) (E (P (S (State.search 31339 40432 41 3) chunk771) D) (E (P (P (P (P (P D (E (J 89 D) D)) D) (E (J 107 D) D)) (E (J 121 D) D)) D) D))) D) D) (E (J 35 (P (P (P (P (P (S (State.search 26257 34048 47 3) chunk776) D) (E (J 205 D) (E (J 229 D) D))) (E (J 265 D) (E (J 315 D) D))) D) (E (J 849 D) (E (J 2153 D) D)))) (E (J 35 (P (P (P (P (P (P (P (P (P D (E (J 121 D) D)) D) D) (E (J 171 D) D)) D) (E (J 259 D) D)) (E (J 363 D) D)) D) (E (J 5965 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk777 : (State.search 847 1064 31 4).Closed :=
  checkCertificate_sound cert_chunk777 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk778 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P D D) D) D) (E (J 129 D) D)) D) D)) (E (P (P (P (P (P (P (P D D) D) D) D) (E (J 131 D) D)) D) (E (J 137 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 139 D) D)) D) (E (J 145 D) D)) (E (J 149 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 141 D) D)) D) (E (J 149 D) D)) (E (J 153 D) D)) D) (E (J 161 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 131 D) D)) D) D) D) D) D) D) (E (J 151 D) D)) D) (E (J 159 D) D)) (E (J 163 D) D)) D) (E (J 173 D) D)) (E (J 179 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk778 : (State.search 24563 31920 97 3).Closed :=
  checkCertificate_sound cert_chunk778 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk779 : Certificate := (P (P (P (P (P (P (P (S (State.search 24563 31920 97 3) chunk778) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 145 D) D)) D) (E (J 149 D) D)) D) D) D) D) D) D) (E (J 175 D) D)) D) (E (J 185 D) D)) (E (J 191 D) D)) D) (E (J 205 D) D)) (E (J 213 D) D)) D) (E (J 235 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 153 D) D)) (E (J 155 D) D)) D) D) (E (J 163 D) D)) D) (E (J 169 D) D)) D) D) D) D) D) D) (E (J 203 D) D)) D) (E (J 217 D) D)) (E (J 227 D) D)) D) (E (J 247 D) D)) (E (J 259 D) D)) D) (E (J 289 D) D)) D) D) D) (E (J 393 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk779 : (State.search 24563 31920 83 3).Closed :=
  checkCertificate_sound cert_chunk779 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk780 : Certificate := (P (P (P (P (P (S (State.search 24563 31920 83 3) chunk779) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 153 D) D)) (E (J 155 D) D)) D) D) D) D) (E (J 167 D) D)) (E (J 171 D) D)) D) D) (E (J 181 D) D)) D) (E (J 189 D) D)) D) D) D) D) D) D) (E (J 231 D) D)) D) (E (J 251 D) D)) (E (J 263 D) D)) D) (E (J 289 D) D)) (E (J 307 D) D)) D) (E (J 349 D) D)) D) D) D) (E (J 515 D) D)) D) D) (E (J 881 D) D)) D) D)) D) D) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 173 D) D)) D) D) (E (J 181 D) D)) (E (J 185 D) D)) D) D) D) D) (E (J 203 D) D)) (E (J 207 D) D)) D) D) (E (J 223 D) D)) D) (E (J 235 D) D)) D) D) D) D) D) D) (E (J 305 D) D)) D) (E (J 339 D) D)) (E (J 359 D) D)) D) (E (J 413 D) D)) (E (J 447 D) D)) D) (E (J 547 D) D)) D) D) D) (E (J 1097 D) D)) D) D) (E (J 9199 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk780 : (State.search 24563 31920 73 3).Closed :=
  checkCertificate_sound cert_chunk780 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk781 : Certificate := (P (P (P (S (State.search 24563 31920 73 3) chunk780) (E (J 83 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 179 D) D)) D) D) (E (J 187 D) D)) D) D) (E (J 195 D) D)) (E (J 199 D) D)) D) D) D) D) (E (J 219 D) D)) (E (J 225 D) D)) D) D) (E (J 243 D) D)) D) (E (J 259 D) D)) D) D) D) D) D) D) (E (J 345 D) D)) D) (E (J 389 D) D)) (E (J 415 D) D)) D) (E (J 489 D) D)) (E (J 539 D) D)) D) (E (J 691 D) D)) D) D) D) (E (J 1883 D) D)) D) D)) D)) D) (E (J 91 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 209 D) D)) D) D) (E (J 221 D) D)) D) D) (E (J 233 D) D)) (E (J 239 D) D)) D) D) D) D) (E (J 269 D) D)) (E (J 277 D) D)) D) D) (E (J 305 D) D)) D) (E (J 329 D) D)) D) D) D) D) D) D) (E (J 483 D) D)) D) (E (J 573 D) D)) (E (J 635 D) D)) D) (E (J 823 D) D)) (E (J 977 D) D)) D) (E (J 1615 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk781 : (State.search 24563 31920 67 3).Closed :=
  checkCertificate_sound cert_chunk781 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk782 : Certificate := (P (P (P (P (S (State.search 24563 31920 67 3) chunk781) D) D) (E (J 105 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 289 D) D)) D) (E (J 301 D) D)) D) D) (E (J 325 D) D)) D) D) (E (J 353 D) D)) (E (J 365 D) D)) D) D) D) D) (E (J 441 D) D)) (E (J 463 D) D)) D) D) (E (J 547 D) D)) D) (E (J 629 D) D)) D) D) D) D) D) D) (E (J 1613 D) D)) D) (E (J 3361 D) D)) (E (J 7835 D) D))) D)) (E (J 111 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 321 D) D)) D) D) (E (J 343 D) D)) D) (E (J 361 D) D)) D) D) (E (J 395 D) D)) D) D) (E (J 437 D) D)) (E (J 455 D) D)) D) D) D) D) (E (J 583 D) D)) (E (J 621 D) D)) D) D) (E (J 781 D) D)) D) (E (J 961 D) D)) D) D) D) D) D) D) (E (J 13735 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk782 : (State.search 24563 31920 59 3).Closed :=
  checkCertificate_sound cert_chunk782 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk783 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) (E (J 385 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 443 D) D)) (E (J 463 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D D) D) (E (J 495 D) D)) (E (J 521 D) D)) D) D) (E (J 631 D) D)) D) D)) D) D) D) D) D) D) (E (J 121 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 651 D) D)) D) D) D) D) (E (J 949 D) D)) (E (J 1053 D) D)) D) D) (E (J 1619 D) D)) D) (E (J 2641 D) D)) D) D)) D)) D) (E (J 125 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 769 D) D)) (E (J 825 D) D)) D) D) D) D) (E (J 1367 D) D)) (E (J 1593 D) D)) D) D) (E (J 3385 D) D)) D) (E (J 17595 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk783 : (State.search 19481 25536 109 3).Closed :=
  checkCertificate_sound cert_chunk783 _ (by decide +kernel)

end OddValuation17
